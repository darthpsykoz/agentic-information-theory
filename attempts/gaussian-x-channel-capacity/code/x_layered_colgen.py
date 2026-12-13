# Column generation for Gaussian layered X-channel schemes with coded time sharing + power control.
# Per phase, tx i has independent Gaussian layers: V_i (private to own rx), U_i (common to own rx), K_i (cross message to other rx, decoded there; nonunique at own-side rx).
# Rx1: intended {V1,U1,K2}, nonunique {U2,K1}, noise {V2}. Rx2 symmetric.
import numpy as np, itertools, sys
from scipy.optimize import linprog, minimize
def C(x): return 0.5*np.log2(1+x)
# rate variable order: V1,U1,K1,V2,U2,K2
names=['V1','U1','K1','V2','U2','K2']
def rx_struct(j):
    if j==0: I=[0,1,5]; N=[4,2]; noise=3; g={0:1,1:1,2:1,3:None,4:None,5:None}
    else: I=[3,4,2]; N=[1,5]; noise=0
    return I,N,noise
def gains(al,j):
    # gain^2 of layer at rx j
    if j==0: return np.array([1,1,1,al**2,al**2,al**2])
    return np.array([al**2,al**2,al**2,1,1,1])
subsets=[]
for j in (0,1):
    I,N,noise=rx_struct(j); D=I+N
    for r in range(1,len(D)+1):
        for S in itertools.combinations(D,r):
            if set(S)&set(I): subsets.append((j,S,noise))
A=np.zeros((len(subsets),6))
for k,(j,S,noise) in enumerate(subsets): A[k,list(S)]=1
def rvec(al,pw):  # pw: 6 layer powers
    out=np.empty(len(subsets))
    for k,(j,S,noise) in enumerate(subsets):
        g=gains(al,j); out[k]=C(np.dot(g[list(S)],pw[list(S)])/(1+g[noise]*pw[noise]))
    return out
def master(cols,R,P):
    G=len(cols); M=A.shape[0]
    pw=np.array(cols); P1=pw[:,:3].sum(1); P2=pw[:,3:].sum(1)
    c=np.concatenate([-np.ones(6),np.zeros(G)])
    Aub=np.block([[A,-R.T],[np.zeros((2,6)),np.stack([P1,P2])]])
    bub=np.concatenate([np.zeros(M),[P,P]])
    Aeq=np.concatenate([np.zeros(6),np.ones(G)])[None]
    res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*(6+G),method='highs')
    y=-res.ineqlin.marginals[:M]; nu=-res.ineqlin.marginals[M:]; mu0=res.eqlin.marginals[0]
    return -res.fun,y,nu,-mu0,res
def run(al,P,iters=40,seed=0,hk_only=False):
    rng=np.random.default_rng(seed)
    cols=[np.zeros(6),np.array([2*P,0,0,0,0,0]),np.array([0,0,0,2*P,0,0]),np.array([P,0,0,P,0,0])]
    for _ in range(300):
        pw=rng.exponential(P/2,size=6)
        if hk_only: pw[[2,5]]=0
        cols.append(pw)
    R=np.array([rvec(al,c) for c in cols])
    for it in range(iters):
        val,y,nu,mu0,res=master(cols,R,P)
        def neg(x):
            pw=np.exp(np.clip(x,-20,6))
            if hk_only: pw=pw*np.array([1,1,0,1,1,0])
            return -(y@rvec(al,pw)-nu[0]*pw[:3].sum()-nu[1]*pw[3:].sum())
        best=[]
        for t in range(30):
            x0=np.log(rng.exponential(P/2,size=6)+1e-6)
            r=minimize(neg,x0,method='Nelder-Mead',options={'maxiter':3000,'xatol':1e-8,'fatol':1e-12})
            best.append((r.fun,r.x))
        best.sort(key=lambda t:t[0])
        added=0
        for f,x in best[:5]:
            if -f>mu0+1e-9:
                pw=np.exp(np.clip(x,-20,6))
                if hk_only: pw=pw*np.array([1,1,0,1,1,0])
                cols.append(pw); R=np.vstack([R,rvec(al,pw)]); added+=1
        print(it,repr(val),"TDMA",C(2*P),"reduced",-best[0][0]-mu0,flush=True)
        if added==0: break
    return val,cols,R
if __name__=="__main__":
    al=float(sys.argv[1]);P=float(sys.argv[2]); hk=len(sys.argv)>3
    val,cols,R=run(al,P,hk_only=hk)
    v,y,nu,mu0,res=master(cols,R,P)
    w=res.x[6:]
    for i in np.where(w>1e-5)[0]: print(np.round(w[i],4),np.round(cols[i],3))
    print("rates",np.round(res.x[:6],4))
