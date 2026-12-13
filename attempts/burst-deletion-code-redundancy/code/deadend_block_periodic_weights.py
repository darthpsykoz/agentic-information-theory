# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
from deadend_poly_transform_vt import prep, transform
n,b=int(sys.argv[1]),int(sys.argv[2]); usepd=int(sys.argv[3]); extra=int(sys.argv[4]) if len(sys.argv)>4 else 0
W,pd,balls=prep(n,b)
L=(n-b+2 if usepd else 2**(b-1)*(n-b+2))+extra
doms={'x':W,'z':transform(W,(1,1),True),'zb':transform(W,(1,1),False),'u':transform(W,(1,)+(0,)*(b-1)+(1,),True),'ub':transform(W,(1,)+(0,)*(b-1)+(1,),False)}
idx=np.arange(n)
key=pd if usepd else 0*pd
for name,Z in doms.items():
  found=0
  for A in range(L):
    for phi in itertools.product(range(L),repeat=b):
      g=(A*(idx//b)+np.array(phi)[idx%b])%L
      s=(Z@g)%L+L*key
      Sb=np.sort(s[balls],axis=1)
      if (np.diff(Sb,axis=1)>0).all():
        found+=1
        if found<=2: print(name,"A",A,"phi",phi)
  print(n,b,"usepd",usepd,"L",L,name,"found",found,flush=True)
