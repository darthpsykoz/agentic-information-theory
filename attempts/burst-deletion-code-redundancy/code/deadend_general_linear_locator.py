# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
from deadend_poly_transform_vt import prep, transform
n,b,L=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); dom=sys.argv[4]
W,pd,balls=prep(n,b)
Z=transform(W,(1,1),True) if dom=='z' else W
found=0
# chunked vectorization over last two coords
for head in itertools.product(range(L),repeat=n-2):
    base=(Z[:,:n-2]@np.array(head)) if n>2 else 0
    for t in itertools.product(range(L),repeat=2):
        s=(base+Z[:,n-2:]@np.array(t))%L+L*pd
        Sb=np.sort(s[balls],axis=1)
        if (np.diff(Sb,axis=1)>0).all():
            found+=1
            if found<=3: print(head+t,flush=True)
print(n,b,L,dom,"found",found)
