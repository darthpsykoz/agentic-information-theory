"""Heuristic (local optimisation, NOT a certificate): Gohari-Anantharam-type upper bound
min_J [CN(X|J) + I(U;J|Z)] for the ternary source; finds no value below half a trit."""
import numpy as np, itertools
from scipy.optimize import minimize
q=3
pts=[(x,y) for x in range(q) for y in range(q)]
X=[[x for x,y in pts],[y for x,y in pts],[(x+y)%q for x,y in pts]]
Zv=[(x-y)%q for x,y in pts]
def ent(p):
    p=p[p>1e-15]; return -(p*np.log2(p)).sum()
def bound(W):  # W: 9 x k row-stochastic P(J|U)
    pu=np.ones(9)/9
    PJ=pu[:,None]*W   # joint U,J
    pj=PJ.sum(0)
    HUJ=ent(PJ.ravel())-ent(pj)
    hx=[]
    for i in range(3):
        M=np.zeros((3,W.shape[1]))
        for u in range(9): M[X[i][u]]+=PJ[u]
        hx.append(ent(M.ravel())-ent(pj))
    cn=min(min(hx),(sum(hx)-HUJ)/2)
    # I(U;J|Z) = H(J|Z) - H(J|U)
    M=np.zeros((3,W.shape[1]))
    for u in range(9): M[Zv[u]]+=PJ[u]
    HJZ=ent(M.ravel())-ent(M.sum(1))
    HJU=ent(PJ.ravel())-ent(pu)
    return cn+HJZ-HJU, cn, HJZ-HJU
def f(theta,k):
    L=theta.reshape(9,k); W=np.exp(L-L.max(1,keepdims=True)); W/=W.sum(1,keepdims=True)
    return bound(W)[0]
rng=np.random.default_rng(1)
best=9
for k in [2,3,4,6,9]:
    for r in range(40):
        th=rng.normal(size=9*k)*3
        res=minimize(f,th,args=(k,),method='Nelder-Mead' if False else 'L-BFGS-B')
        if res.fun<best-1e-9:
            best=res.fun; L=res.x.reshape(9,k); W=np.exp(L-L.max(1,keepdims=True)); W/=W.sum(1,keepdims=True)
            print(k,r,res.fun,bound(W)); bestW=W
print("half trit",np.log2(3)/2)
np.set_printoptions(precision=3,suppress=True); print(bestW)
