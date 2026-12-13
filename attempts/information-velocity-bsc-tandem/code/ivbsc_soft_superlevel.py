"""Stationary 'soft super-level' schemes: two hard levels (Na,Ka),(Nb,Kb) where the level-b node decodes by
exact ML on the raw level-a sub-bits of its last level-a segment (no extra delay). Prints the Pareto front
(stationary cost, fixed-point threshold). Compare hard stationary (N,K): cost (N-1)/(K-N).
Run: python3 ivbsc_soft_superlevel.py   (seconds)
"""
import numpy as np, itertools, sys
from scipy.stats import binom
def fK(e,K): return -0.5*np.expm1(K*np.log1p(-2*e))
def maj(q,N): return binom.sf((N-1)//2,N,q)

def psi(e,Na,Ka,Nb,Kb):
    """soft super-level: input hard crossover e (array). returns output crossover."""
    e=np.atleast_1d(e)
    s=fK(e,Ka)                       # sub-bit crossover over one level-a segment
    ea=maj(s,Na)                     # hard level-a error
    a=fK(ea,Kb-1)                    # composite hard error before last level-a segment
    k=np.arange(Na+1)
    P0=(1-a)[:,None]*binom.pmf(k[None,:],Na,1-s[:,None])+a[:,None]*binom.pmf(k[None,:],Na,s[:,None])
    P1=P0[:,::-1]
    with np.errstate(divide='ignore'):
        l=np.log(P0)-np.log(P1)
    # antisymmetrize
    l=0.5*(l-l[:,::-1])
    # distribution of sum of Nb iid copies: enumerate count-multisets via convolution on index tuples
    err=np.zeros(len(e))
    from math import factorial
    from collections import Counter
    for tup in itertools.combinations_with_replacement(range(Na+1),Nb):
        mult=factorial(Nb)
        for v in Counter(tup).values(): mult//=factorial(v)
        pr=mult*np.prod(P0[:,list(tup)],axis=1)
        L=l[:,list(tup)].sum(axis=1)
        err+=pr*np.where(L<-1e-9,1.0,np.where(L>1e-9,0.0,0.5))
    return err

if __name__=="__main__":
    # stationary super-level search: threshold e* and cost
    res=[]
    for Na in [3,5]:
        for Nb in [3,5]:
            for Ka in range(2,41,2):
                for Kb in range(2,41,2):
                    rho=Na*Nb/(Ka*Kb)
                    if rho>=1: continue
                    cost=((Na-1)/Ka+(Nb-1)*Na/(Ka*Kb))/(1-rho)
                    grid=np.exp(np.linspace(np.log(1e-12),np.log(0.2),150))
                    out=psi(grid,Na,Ka,Nb,Kb)
                    ok=out<grid
                    # largest e such that ok on all of [1e-12,e]
                    if not ok[0]: continue
                    idx=np.argmin(ok) if not ok.all() else len(ok)
                    thr=grid[idx-1]
                    res.append((cost,thr,Na,Ka,Nb,Kb))
    res.sort()
    # pareto front: for thresholds, min cost
    best={}
    for c,t,*p in res:
        print_ok=True
    import math
    front=[]
    for c,t,*p in sorted(res,key=lambda z:-z[1]):
        if not front or c<front[-1][0]:
            front.append((c,t,*p))
    for f in front: print(f)
