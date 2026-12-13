# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
from math import gcd
def minL(n,b,Tfun,usepd=True):
    W=np.array(words(n),dtype=np.int64)
    P=np.array([W[:,r::b].sum(1)%2 for r in range(b)]).T
    pd=np.zeros(len(W),dtype=np.int64)
    if usepd:
        for r in range(1,b): pd=pd*2+(P[:,r]^P[:,0])
    T=Tfun(W)
    diffs=set()
    for y in words(n-b):
        ball=[toint(x) for x in ins_ball(y,b)]
        groups={}
        for v in ball: groups.setdefault(pd[v],[]).append(T[v])
        for g in groups.values():
            for a,c in itertools.combinations(g,2):
                diffs.add(abs(int(a-c)))
    if 0 in diffs: return None
    L=2
    while any(dd%L==0 for dd in diffs): L+=1
    return L
fams={
 'VT':lambda W: W@np.arange(1,W.shape[1]+1),
 'VTrow':lambda W: W@(np.arange(W.shape[1])//B+1),
}
if __name__=="__main__":
 for B in (2,3,4):
   for n in range(B+2,13 if B<4 else 13):
     print(B,n,{k:minL(n,B,f) for k,f in fams.items()}, "m+2=",n-B+2, flush=True)
 