# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
# syndrome = (P_r xor P_0, r=1..b-1 ; sum w_i x_i mod Mp)
n,b,Mp=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
W=np.array(words(n),dtype=np.int64)
P=np.array([W[:,r::b].sum(1)%2 for r in range(b)]).T
pd=np.zeros(len(W),dtype=np.int64)
for r in range(1,b): pd=pd*2+(P[:,r]^P[:,0])
balls=[sorted(toint(x) for x in ins_ball(y,b)) for y in words(n-b)]
balls=np.array(balls)
found=0
for w in itertools.product(range(Mp),repeat=n):
    s=(W@np.array(w))%Mp + Mp*pd
    Sb=np.sort(s[balls],axis=1)
    if (np.diff(Sb,axis=1)>0).all():
        found+=1
        if found<=8: print(w)
print(n,b,Mp,"found",found)
