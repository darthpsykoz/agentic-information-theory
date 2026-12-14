"""Independent referee re-checks (Pass 2), floating point / mpmath; NOT certified, evidence only.

Part 1: recomputes the asymmetric scheme of Definition 1 at rho = 1/2, p = 5 from the raw 5x5
covariance of (S1,S2,W1,W2,Z) at 40 digits: D1 = D2 = 1/sqrt(22)+1/132, det Cov(U|Y) = 1,
received power H = u t*, individual slacks (nats), and the parameters of Remark 1.
Part 2: an independent re-implementation of Lapidoth-Tinguely Cor. IV.7 (IEEE T-IT 56(6), 2010,
p. 2725, symmetric superposition scheme), optimized over (alpha, R) with the rate constraint
active; expected 0.220789874539.
Part 3: the Wyner-common-information necessary conditions of Guler-Gunduz-Yener (IEEE T-IT 2018,
Th. 4 / Cor. 5, Gaussian evaluation) at D1 = D2 = D, maximized over the Gaussian conditioning
family S_i = alpha_i Z + noise, alpha_1 alpha_2 = rho; compared with LT Cor. IV.1 and F(t*).

Run: python3 referee_round2_checks.py   (about 1 minute; output in referee_round2_checks_output.txt)
"""
import numpy as np, mpmath as mp
from scipy.optimize import minimize
mp.mp.dps=40
r=mp.mpf(1)/2; p=mp.mpf(5)
a,b=1+r,1-r; T=1+2*a*p; C=a*(1+2*p); u=mp.sqrt(a*C/b)
ts=max(1,C/(r+u)); F=lambda t:(a*t/(C-r*t)+b/t)/2
print("F(ts)",F(ts)," target",1/mp.sqrt(22)+mp.mpf(1)/132, "bu",b*u)
v=(ts-1)/2; c=mp.sqrt(p-v)
K0=((u-1)/a+2*v/b)/2; gam=((u-1)/a-2*v/b)/2
Sig=2*a*c*(r+u)/(b*u**2); disc=Sig**2-4*gam
g1=(Sig+mp.sqrt(disc))/2; g2=(Sig-mp.sqrt(disc))/2
q1=K0-g1**2; q2=K0-g2**2; d1=(c-g1)/mp.sqrt(q1); d2=(c-g2)/mp.sqrt(q2)
print("c",c,"q",q1,q2,"g",g1,g2,"d",d1,d2,"pow",c**2+d1**2,c**2+d2**2)
# raw covariance in basis (S1,S2,W1,W2,Z)
M=mp.matrix(5,5)
for i in range(5): M[i,i]=1
M[0,1]=M[1,0]=r
def vec(*x): return mp.matrix([list(x)])
U1=vec(mp.sqrt(q1),0,1,0,0); U2=vec(0,mp.sqrt(q2),0,1,0)
Y=vec(c,c,d1,d2,1); S1=vec(1,0,0,0,0); S2=vec(0,1,0,0,0)
def cov(Xs,Os):
    X=mp.matrix([list(x) for x in Xs]) if len(Xs)>1 else Xs[0]
    O=mp.matrix(len(Os),5)
    for i,o in enumerate(Os):
        for j in range(5): O[i,j]=o[0,j]
    if len(Xs)>1:
        X=mp.matrix(len(Xs),5)
        for i,x in enumerate(Xs):
            for j in range(5): X[i,j]=x[0,j]
    Sxo=X*M*O.T
    return X*M*X.T - Sxo*mp.inverse(O*M*O.T)*Sxo.T
D1=cov([S1],[U1,U2,Y])[0,0]; D2=cov([S2],[U1,U2,Y])[0,0]
print("D1,D2",D1,D2)
print("detCov(U|Y)",mp.det(cov([U1,U2],[Y])))
print("slack1 nats",-mp.log(cov([U1],[U2,Y])[0,0])/2,"slack2",-mp.log(cov([U2],[U1,Y])[0,0])/2)
print("H",(Y*M*Y.T)[0,0]," u*ts",u*ts)
# LT Cor IV.7 independent implementation
def lt7(al,R,P=5.0,rho=0.5,s2=1.0,N=1.0):
    x=2**(-2*R); rt=rho*(1-x)
    num=P-al**2*s2*x
    if num<0: return None
    be=np.sqrt(num/(s2*(1-x)))-al
    k1=s2*(1-x); k2=s2*rho*(1-x)**2; k3=(al+be+al*rho)*k1+be*k2
    c1,c2,c3=k1,rho*k1,(al*s2+be*k1)*(1+rho); k4=2*al*c3+2*be*k3+N
    K=np.array([[k1,k2,k3],[k2,k1,k3],[k3,k3,k4]]); cv=np.array([c1,c2,c3])
    D=s2-cv@np.linalg.solve(K,cv)
    nu1=s2*x*(1-rho*rt)/(1-rt**2); nu3=s2*rho*x**2/(1-rt**2)
    bp=al*(1+rho*x/(1-rt**2)*(1-rt))+be; Np=2*al**2*(nu1+nu3)+N
    sl=0.25*np.log2((2*bp**2*k1*(1+rt)+Np)/(Np*(1-rt**2)))-R
    return D,sl
best=(9,None)
for R in np.linspace(0.3,1.5,600):
    for al in np.linspace(0,np.sqrt(5),600):
        o=lt7(al,R)
        if o and o[1]>=0 and o[0]<best[0]: best=(o[0],(al,R))
print("grid",best)
# constrained refinement: the rate constraint is active -> solve R on boundary for each alpha
from scipy.optimize import brentq, minimize_scalar
def Dal(al):
    f=lambda R:(lt7(al,R) or (0,-1))[1]
    Rs=np.linspace(0.05,3,3000); vals=[f(R) for R in Rs]
    # largest feasible R
    idx=max(i for i,vv in enumerate(vals) if vv>=0)
    Rb=brentq(f,Rs[idx],Rs[idx+1]) if idx+1<len(Rs) else Rs[idx]
    return lt7(al,Rb*(1-1e-13))[0]
res=minimize_scalar(Dal,bounds=(0.5,1.3),method='bounded',options={'xatol':1e-12})
print("LT IV.7 refined %.12f at alpha %.8f"%(res.fun,res.x))

from scipy.optimize import brentq
def Rjoint(D,r):
    if D<1-r: return 0.5*np.log((1-r*r)/D**2)
    den=D*D-(r-(1-D))**2
    return max(0,0.5*np.log((1-r*r)/den)) if den>0 else 0
def feasible(D,r,P,a1,nb=401):
    a2=r/a1
    R1=max(0,0.5*np.log((1-a1**2)/D)) if a1<1 else 0
    R2=max(0,0.5*np.log((1-a2**2)/D))
    RJ=Rjoint(D,r)
    bs=np.linspace(0,1,nb)
    B1,B2=np.meshgrid(bs,bs)
    ok=(R1<=0.5*np.log(1+B1*P)+1e-15)&(R2<=0.5*np.log(1+B2*P)+1e-15)&(R1+R2<=0.5*np.log(1+(B1+B2)*P)+1e-15)&(RJ<=0.5*np.log(1+2*P+2*P*np.sqrt((1-B1)*(1-B2)))+1e-15)
    return ok.any()
def ggy_bound(r,P):
    best=0
    for a1 in np.linspace(np.sqrt(r),1,41)[:-1]:
        lo,hi=1e-4,1.0
        for _ in range(40):
            m=(lo+hi)/2
            if feasible(m,r,P,a1): hi=m
            else: lo=m
        best=max(best,lo)
    return best
def Fbound(r,P):
    a,b=1+r,1-r;C=a*(1+2*P);T=1+2*a*P
    return (1+a*b*P)/T if T*T<=a*C/b else np.sqrt(a*b/C)+b*r/(2*C)
for r,P in [(0.5,5),(0.5,1),(0.5,2),(0.25,3),(0.9,6),(0.5,0.75)]:
    print(r,P,"GGY Th4 (Gauss, Z-family)",round(ggy_bound(r,P),6),"LT",round(np.sqrt((1-r*r)/(2*P*(1+r)+1)),6),"sqrt(b/(1+2p))",round(np.sqrt((1-r)/(1+2*P)),6),"F",round(Fbound(r,P),6))
