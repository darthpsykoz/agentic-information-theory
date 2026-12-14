"""Parametric LP: psi1(u)=sum_d a_d e^{-d rho u}, psi2 likewise (b_d),
V(z)=c z + sum_k g_k e^{-beta_k z},  sum g_k = c, g_k>=0.  Count-2 scan genie (any order).
Constraints sampled on grids; returns c and coefficients (heuristic; rigorous check separate)."""
import numpy as np, math, scipy.sparse as sp
from scipy.optimize import linprog
p1=lambda x:-np.expm1(-x)
def p2(x):
    x=np.asarray(x,float); out=np.where(x<1e-3, x*x/2-x**3/3+x**4/8-x**5/30, 1-(1+x)*np.exp(-np.maximum(x,1e-300)))
    return out
def build(D=8,rho=0.5,betas=(0.47,),ug=None,fg=None,zg=None,xg=None):
    if ug is None: ug=np.concatenate([np.geomspace(1e-3,0.5,20),np.linspace(0.55,3,30),np.linspace(3.2,8,13),[10,13,17,25]])
    if fg is None: fg=np.concatenate([[1e-4,1e-3,3e-3,1e-2,0.02,0.04],np.linspace(0.06,0.94,23),[0.97,0.99,1.0]])
    if zg is None: zg=np.concatenate([np.linspace(0,1,11),np.linspace(1.2,4,15),np.linspace(4.5,10,12),[12,15,20,30,50]])
    if xg is None: xg=np.concatenate([np.geomspace(1e-3,0.3,10),np.linspace(0.35,4,40),np.linspace(4.2,10,12),[12,16,25]])
    K=len(betas); nv=1+2*(D+1)+K
    ic=0; ia=1; ib=1+D+1; ig=1+2*(D+1)
    from math import comb
    def basis(u):
        s=np.exp(-np.atleast_1d(np.asarray(u,float))*rho)[:,None]; k=np.arange(D+1)[None,:]
        return np.array([comb(D,j) for j in range(D+1)])[None,:]*s**k*(1-s)**(D-k)
    rows=[]; rhs=[]; mflag=[]
    def add(row,b,m=0): rows.append(row); rhs.append(b); mflag.append(m)
    # psi1(0)=1-c ; sum g = c
    r=np.zeros(nv); r[ia+D]=1; r[ic]=1; add(r,1); add(-r,-1)
    r=np.zeros(nv); r[ig:ig+K]=1; r[ic]=-1; add(r,0); add(-r,0)
    for k in range(K): r=np.zeros(nv); r[ig+k]=-1; add(r,0)
    # positivity of psi on grid
    for u in np.concatenate([ug,[0,40,100]]):
        bb=basis(u)[0]; r=np.zeros(nv); r[ia:ia+D+1]=-bb; add(r,0); r=np.zeros(nv); r[ib:ib+D+1]=-bb; add(r,-0.0)
    bet=np.array(betas)
    # fresh: T0(x)+z T1(x) - V(z) <= 0
    for x in xg:
        for z in zg:
            r=np.zeros(nv)
            r[ib:ib+D+1]+=p2(x)*basis(x)[0]; r[ic]+=z*math.exp(-x); r[ia:ia+D+1]+=z*p1(x)*basis(x)[0]
            r[ic]-=z; r[ig:ig+K]-=np.exp(-bet*z)
            add(r,-x*math.exp(-x),1)
    # G steps
    for T in ('G1','G2'):
        for u in ug:
            for f in fg:
                A=f*u; B=u-A
                if f>=1.0: A=u; B=0.0
                if T=='G1':
                    pu=p1(u); q0=math.exp(-A)*p1(B)/pu; q1=A*math.exp(-A)/pu; q2=p2(A)/pu
                else:
                    pu=p2(u); q0=math.exp(-A)*p2(B)/pu; q1=A*math.exp(-A)*p1(B)/pu; q2=p2(A)/pu
                q2=float(q2); q0=float(q0); q1=float(q1)
                bu=basis(u)[0]; bA=basis(A)[0]; bB=basis(B)[0]
                for z in zg:
                    r=np.zeros(nv); const=0.0
                    if T=='G1':
                        r[ia:ia+D+1]+=q0*(1+z)*(bB-bu)
                        const+=q1; r[ic]-=q1; r[ia:ia+D+1]-=q1*bu
                        r[ib:ib+D+1]+=q2*bA; r[ia:ia+D+1]-=q2*bu
                        r[ia:ia+D+1]+=z*(1-q0)*(bA-bu)
                    else:
                        k=1+z
                        r[ib:ib+D+1]+=q0*k*(bB-bu)
                        const+=q1*k; r[ic]-=q1*k
                        if B>0: r[ia:ia+D+1]+=q1*k*bB
                        r[ib:ib+D+1]-=q1*k*bu
                        r[ib:ib+D+1]+=q2*k*(bA-bu)
                    # + q0 V(z+t) - V(z), with q0*t=q1
                    r[ic]+=q0*z+q1 - z
                    if q0>0: r[ig:ig+K]+=q0*np.exp(-bet*(z+q1/q0))
                    r[ig:ig+K]-=np.exp(-bet*z)
                    nm=1-q0
                    add(r/nm,-const/nm,1)
    build.mflag=np.array(mflag)
    return np.array(rows),np.array(rhs),(ic,ia,ib,ig,D,rho,betas)
def solve_margin(cfix,**kw):
    Aub,bub,meta=build(**kw)
    nv=Aub.shape[1]
    # variables x (nv) + m ; fix c
    import numpy as np
    n0=len(bub)
    A=np.hstack([Aub,build.mflag[:,None].astype(float)])
    # do not add margin to the equality-like first 4 rows, gamma>=0 rows, and positivity rows
    cobj=np.zeros(nv+1); cobj[-1]=-1
    bounds=[(None,None)]*(nv+1); bounds[0]=(cfix,cfix); bounds[-1]=(None,0.05)
    res=linprog(cobj,A_ub=sp.csr_matrix(A),b_ub=bub,bounds=bounds,method='highs')
    return res,meta
def solve(**kw):
    Aub,bub,meta=build(**kw)
    nv=Aub.shape[1]; cobj=np.zeros(nv); cobj[0]=1
    res=linprog(cobj,A_ub=sp.csr_matrix(Aub),b_ub=bub,bounds=[(None,None)]*nv,method='highs')
    return res,meta
if __name__=='__main__':
    # (1) 1-exponential framework limit (sampled LP; heuristic): min c over psi for several beta
    for beta in [0.455,0.46,0.465,0.47,0.475,0.48]:
        res,meta=solve(D=12,rho=0.35,betas=(beta,))
        print(f"beta={beta}: sampled-LP min c = {res.fun:.6f}",flush=True)
    # (2) design of the certified coefficients: c fixed to 0.551, maximize sampled margin
    ug=np.concatenate([np.geomspace(1e-3,0.5,30),np.linspace(0.52,3,50),np.linspace(3.05,10,50),np.linspace(10.2,30,40),[33,36,40,45,50,60,70,90]])
    fg=np.concatenate([[1e-6,1e-4,1e-3,3e-3,1e-2,0.02,0.04],np.linspace(0.06,0.94,23),[0.97,0.99,1.0]])
    xg=np.concatenate([np.geomspace(1e-3,0.3,10),np.linspace(0.35,4,40),np.linspace(4.2,12,30),np.linspace(12.5,30,25),[35,45,70]])
    zg=np.concatenate([np.linspace(0,1,6),np.linspace(1.3,4,10),np.linspace(4.6,10,7),[12,15,20,30,50,100]])
    res,meta=solve_margin(0.551,D=12,rho=0.35,betas=(0.465,),ug=ug,fg=fg,xg=xg,zg=zg)
    print("sampled margin at c=0.551:",-res.fun)
    a=np.round(res.x[1:14]*1e6).astype(int).tolist(); b=np.round(res.x[14:27]*1e6).astype(int).tolist(); a[-1]=449000
    print("A1 =",a); print("B2 =",b)
