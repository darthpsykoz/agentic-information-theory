#!/usr/bin/env python3
"""Numerical probe (NOT a proof): do partial folds beat the full-fold envelope K in the
per-letter folding functional over Z_p with Hamming cost?

For a map g: Z_p -> Z_p (image size between 2 and p-1) and a law sigma of S0 on Z_p,
value = H(sigma) - H(g(S0)+Z) - K(P[g(S0) != S0]),  K = u.c.e.[h(w)+w log2(p-1) - H(Z)]^+.
Positive value => single-user dirty-paper capacity strictly exceeds the full-fold
(common linear code) rate, i.e. the binary-type argument cannot close the DMAC.

Usage: python3 claude_opus_partial_fold_probe.py P TRIALS   (noise laws ~ Dirichlet(0.7), seed 1)
Recorded runs (attempt file): P=3 TRIALS=40 -> max value -0.0054 (no excess);
P=4 TRIALS=25 -> max value +0.149 (excess).  F_5 examples were found with fp_test-style search
(see attempt file) and the F_5 one is certified rigorously in claude_opus_noisy_binary_dmac.py (D2).
"""
import numpy as np, itertools
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def H(p):
    p=np.asarray(p,float); p=p[p>1e-15]; return float(-(p*np.log2(p)).sum())
def envelope(pr,Z):
    HZ=H(Z); W=np.linspace(0,(pr-1)/pr,20001)
    phi=np.array([H([1-w]+[w/(pr-1)]*(pr-1)) for w in W])-HZ
    pts=list(zip(W,np.maximum(phi,0))); hull=[]
    for P in pts:
        while len(hull)>=2 and (hull[-1][0]-hull[-2][0])*(P[1]-hull[-2][1])-(hull[-1][1]-hull[-2][1])*(P[0]-hull[-2][0])>=0: hull.pop()
        hull.append(P)
    hx,hy=map(np.array,zip(*hull))
    return lambda w: float(np.interp(min(w,W[-1]),hx,hy))
def best(pr,Z,maps,NR=3):
    K=envelope(pr,Z); worst=(-9,None,None)
    for g in maps:
        g=np.array(g)
        def val(x):
            x=np.clip(x,-30,30); s=np.exp(x); s/=s.sum()
            G=np.bincount(g,weights=s,minlength=pr)
            GZ=np.array([sum(G[a]*Z[(b-a)%pr] for a in range(pr)) for b in range(pr)])
            cost=s[g!=np.arange(pr)].sum()
            return H(s)-H(GZ)-K(cost)
        for _ in range(NR):
            r=minimize(lambda x:-val(x),rng.normal(size=pr)*2,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':6000})
            if -r.fun>worst[0]:
                x=np.clip(r.x,-30,30); s=np.exp(x); s/=s.sum(); worst=(-r.fun,tuple(int(v) for v in g),s)
    return worst
import sys
pr=int(sys.argv[1]); trials=int(sys.argv[2])
maps=list(itertools.product(range(pr),repeat=pr))
# only partial maps (image size between 2 and pr-1) matter beyond full fold/bijection
maps=[g for g in maps if 2<=len(set(g))<=pr-1]
mx=-1
for t in range(trials):
    Z=rng.dirichlet(np.ones(pr)*0.7)
    w=best(pr,Z,maps,NR=2)
    print(round(w[0],6),pr,list(np.round(Z,4)),w[1],flush=True)
