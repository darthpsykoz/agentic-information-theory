# Dead-end search (see attempt file, Dead ends). Usage: see argv parsing below. Exact integer checks.
import sys, numpy as np, itertools
from common import *
n,b=int(sys.argv[1]),int(sys.argv[2]); mods=[int(t) for t in sys.argv[3].split(',')]
M=2**(b-1)*(n-b+2); assert np.prod(mods)==M
W=np.array(words(n),dtype=np.int64)
balls=np.array([sorted(toint(x) for x in ins_ball(y,b)) for y in words(n-b)])
elems=list(itertools.product(*[range(m) for m in mods]))
mods_a=np.array(mods)
mult=np.cumprod([1]+mods[:-1])
found=0
for w in itertools.product(range(len(elems)),repeat=n):
    wv=np.array([elems[i] for i in w])   # n x k
    s=(W@wv)%mods_a                       # 2^n x k
    code=s@mult
    Sb=np.sort(code[balls],axis=1)
    if (np.diff(Sb,axis=1)>0).all():
        found+=1
        if found<=10: print([elems[i] for i in w])
print("found",found)
