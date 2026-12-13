# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
n,b=int(sys.argv[1]),int(sys.argv[2]); Lmax=int(sys.argv[3])
W=np.array(words(n),dtype=np.int64)
Z=W.copy(); Z[:,:-1]=W[:,:-1]^W[:,1:]
P=np.array([W[:,r::b].sum(1)%2 for r in range(b)]).T
pd=np.zeros(len(W),dtype=np.int64)
for r in range(1,b): pd=pd*2+(P[:,r]^P[:,0])
balls=np.array([sorted(toint(x) for x in ins_ball(y,b)) for y in words(n-b)])
idx=np.arange(n)
for L in range(n-b+2,Lmax+1):
  found=0
  for a in range(0,L):
    for phi in itertools.product(range(L),repeat=b-1):
      ph=np.array((0,)+phi)
      g=(a*idx+ph[idx%b])%L
      s=(Z@g)%L + L*pd
      Sb=np.sort(s[balls],axis=1)
      if (np.diff(Sb,axis=1)>0).all():
        found+=1
        if found<=3: print("L",L,"a",a,"phi",(0,)+phi)
  if found: print(n,b,"min L",L,"count",found,"m+2=",n-b+2,flush=True); break
else: print(n,b,"none up to",Lmax)
