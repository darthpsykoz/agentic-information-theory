# Adversarial test of Lemma 6: dist(2C,V) <= delta(sigma) over normalized KKT data, d2=1.
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(11)
def msqrt(X):
    w,V=np.linalg.eigh((X+X.T)/2); return (V*np.sqrt(np.clip(w,0,None)))@V.T
def delta(sig):
    s=sig**2; ls=np.linspace(0,1/(1+s),40001)
    f=s*(1-(1-s)*ls)**2+s*(1-s)*ls*(1-(1+s)*ls)/(1-s+s*s*ls)
    return max(sig,np.sqrt(f.max()))
def dist(p,R):
    # min_{|z|<=1} |p - R z| : solve via eigen-decomp of R (sym PSD) and bisection on multiplier
    w,V=np.linalg.eigh(R); q=V.T@p
    def z_of(mu): return w*q/(w**2+mu)
    if np.linalg.norm(np.where(w>1e-14,q/np.where(w>1e-14,w,1),0))<=1 and np.all(np.abs(q[w<=1e-14])<1e-14):
        return 0.0
    lo,hi=0.0,1.0
    while np.linalg.norm(z_of(hi))>1: hi*=2
    for _ in range(200):
        mid=(lo+hi)/2
        if np.linalg.norm(z_of(mid))>1: lo=mid
        else: hi=mid
    z=z_of(hi); return np.linalg.norm(q-w*z)
def data(params,d1,sig):
    s=sig**2
    e=np.zeros(d1); e[0]=1
    a=1/(1+np.exp(-params[0]))  # fraction for l2
    G=params[1:1+d1*d1].reshape(d1,d1)
    # L1 = Delta^{1/2} T Delta^{1/2} with 0<=T<=I, T = G G^T/(1+|G|^2) projected
    T=G@G.T; T=T/(1+np.linalg.eigvalsh(T).max())*(1/(1+np.exp(-params[-1])))*1.0
    l2max=1.0
    l2=a*l2max
    Delta=np.eye(d1)-s*l2*np.outer(e,e)
    Dh=msqrt(Delta)
    L1=Dh@T@Dh
    l1=e@L1@e
    m2=1-l2-s*l1
    if m2<0:  # shrink l2 to satisfy
        return None
    M1=np.eye(d1)-L1-s*l2*np.outer(e,e)
    C=sig*e; c1=sig*(L1@e+l2*e)
    p=2*C-c1; R=np.sqrt(m2)*msqrt(M1)
    return dist(p,R)
worst=-1
for trial in range(3000):
    d1=int(rng.choice([1,2,3,4])); sig=rng.uniform(0.05,0.995)
    x0=rng.standard_normal(2+d1*d1)*2
    def obj(x):
        v=data(x,d1,sig); return 1.0 if v is None else -v
    r=minimize(obj,x0,method='Nelder-Mead',options={'maxiter':400,'xatol':1e-9,'fatol':1e-12})
    v=-r.fun; dl=delta(sig)
    if v-dl>worst: worst=v-dl; wrec=(d1,sig,v,dl)
print("max over trials of dist - delta(sigma):",worst, "at (d1,sigma,dist,delta)=",wrec)
