# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
from math import gcd
def prep(n,b):
    W=np.array(words(n),dtype=np.int64)
    P=np.array([W[:,r::b].sum(1)%2 for r in range(b)]).T
    pd=np.zeros(len(W),dtype=np.int64)
    for r in range(1,b): pd=pd*2+(P[:,r]^P[:,0])
    balls=np.array([sorted(toint(x) for x in ins_ball(y,b)) for y in words(n-b)])
    return W,pd,balls
def transform(W,h,fwd=True):
    n=W.shape[1]; Z=np.zeros_like(W)
    for k,hk in enumerate(h):
        if not hk: continue
        if fwd: Z[:,:n-k]^=W[:,k:]
        else: Z[:,k:]^=W[:,:n-k]
    return Z
def minL(T,balls,pd,usepd,Lmax):
    key=pd if usepd else np.zeros_like(pd)
    diffs=set()
    Tb=T[balls]; Kb=key[balls]
    for row,krow in zip(Tb,Kb):
        for kk in set(krow.tolist()):
            v=row[krow==kk]
            dd=np.abs(v[:,None]-v[None,:])[np.triu_indices(len(v),1)]
            diffs.update(dd.tolist())
    if 0 in diffs: return None
    for L in range(2,Lmax+1):
        if all(d%L for d in diffs): return L
    return None
if __name__=="__main__":
    b=int(sys.argv[1])
    for n in range(b+2,int(sys.argv[2])+1):
        W,pd,balls=prep(n,b)
        res={}
        for deg in range(1,b+2):
          for tail in itertools.product((0,1),repeat=deg-1):
            h=(1,)+tail+(1,)
            for fwd in (True,False):
              Z=transform(W,h,fwd)
              T=Z@np.arange(1,n+1)
              a=minL(T,balls,pd,False,4*2**(b-1)*n); c=minL(T,balls,pd,True,4*n)
              if a or c: res[(''.join(map(str,h)),fwd)]=(a,c)
        print(b,n,"perfect",2**(b-1)*(n-b+2),"m+2",n-b+2,res,flush=True)
