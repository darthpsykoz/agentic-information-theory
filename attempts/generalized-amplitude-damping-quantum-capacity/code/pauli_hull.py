import numpy as np
from scipy.optimize import linprog
rng=np.random.default_rng(0)
def f(p): return (p**2).sum()-4*np.sqrt(np.prod(p))-0.5
N=200000
P=rng.dirichlet([0.5]*4,size=N)
P=np.vstack([P,rng.dirichlet([1]*4,size=N)])
vals=(P**2).sum(1)-4*np.sqrt(P.prod(1))-0.5
A=P[vals<=0]
c=np.full(4,0.25)
def tob(p):
    lo=0.0
    d=p-c
    neg=d<0
    hi=np.min(-c[neg]/d[neg])
    if f(c+hi*d)<=0: return c+hi*d
    for _ in range(60):
        m=(lo+hi)/2
        if f(c+m*d)<=0: lo=m
        else: hi=m
    return c+lo*d
B=np.array([tob(p) for p in A[:20000]])
def inhull(x,pts):
    n=len(pts)
    res=linprog(np.zeros(n),A_eq=np.vstack([pts.T,np.ones(n)]),b_eq=np.append(x,1),bounds=(0,None),method='highs')
    return res.status==0
for q in [0.1464,0.145,0.144,0.142,0.14,0.135]:
    x=np.array([(1-q)**2,q*(1-q),q*q,q*(1-q)])
    print(q,f(x),inhull(x,B))
for pd in [0.25,0.245,0.24]:
    x=np.array([1-pd]+[pd/3]*3)
    print('dep',pd,f(x),inhull(x,B))
