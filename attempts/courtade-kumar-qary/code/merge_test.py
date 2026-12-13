import numpy as np, itertools, sys
rng=np.random.default_rng(1)
def Phi(u):
    u=np.asarray(u,float); out=np.zeros_like(u); m=u>0; out[m]=u[m]*np.log(u[m]); return out
def T(F,axes,r):
    a=1-r
    return r*F + a*F.mean(axis=axes,keepdims=True)
def gaps(A,r,c):
    F=A.astype(float)
    full=F
    for ax in range(F.ndim): full=T(full,ax,r)
    L=Phi(c+full).mean()
    out=[]
    for pair in itertools.combinations(range(F.ndim),2):
        G=T(F,pair,r)
        for ax in range(F.ndim):
            if ax not in pair: G=T(G,ax,r)
        out.append(L-Phi(c+G).mean())
    return out
shape=tuple(int(s) for s in sys.argv[1].split('x'))
N=int(sys.argv[2])
worst=-1;wa=None
for t in range(N):
    dens=rng.uniform(0.05,0.95)
    A=rng.random(shape)<dens
    if A.sum()==0 or A.all(): continue
    r=rng.choice([0.05,0.2,0.4,0.6,0.8,0.9,0.97])
    c=rng.choice([0,0,0.01,0.1,1.0])
    g=max(gaps(A,r,c))
    if g>worst: worst=g;wa=(A.astype(int).tolist(),r,c)
print("worst LHS-RHS",worst); print(wa)
