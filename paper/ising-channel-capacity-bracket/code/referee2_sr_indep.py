# Independent float check of the Sharov-Roth quantity for the order-3 kernel of Table IV.
# Enumerates X_{-2..4} (X_{-2}^0 = initial context ~ stationary), Z_1..Z_4, Y_t = X_t if X_t==X_{t-1} else Z_t.
import itertools, numpy as np
N=[94470,1048471,2526,114166,934251,1048471,105,954214]
K=np.array(N)/2**20
mu=3
# stationary distribution of context (x_{t-2},x_{t-1},x_t) as integer c=4a+2b+c (most recent LSB)
P=np.zeros((8,8))
for s in range(8):
    for b in (0,1):
        P[s,((s<<1)|b)&7]+= K[s] if b else 1-K[s]
w,v=np.linalg.eig(P.T); pi=np.real(v[:,np.argmin(abs(w-1))]); pi/=pi.sum()
from collections import defaultdict
J=defaultdict(float)   # key: (x1, y2,y3,y4, s1)
for s1 in range(8):
    for xs in itertools.product((0,1),repeat=3):  # x2,x3,x4
        p=pi[s1]; s=s1; x=[ (s1>>2)&1, (s1>>1)&1, s1&1 ]  # x_{-1},x_0,x_1
        for b in xs:
            p*= K[s] if b else 1-K[s]; s=((s<<1)|b)&7; x.append(b)
        # x indices: x[0]=X_{-1}, x[1]=X_0, x[2]=X_1, x[3]=X_2, x[4]=X_3, x[5]=X_4
        for zs in itertools.product((0,1),repeat=3):
            y=[]
            for t,z in zip((3,4,5),zs):
                y.append(x[t] if x[t]==x[t-1] else z)
            J[(x[2],)+tuple(y)+(s1,)]+=p/8
def H(d):
    a=np.array([q for q in d.values() if q>0]); return -(a*np.log2(a)).sum()
def marg(f):
    d=defaultdict(float)
    for k,q in J.items(): d[f(k)]+=q
    return d
pf=sum(pi[s]*(K[s] if (s&1)==0 else 1-K[s]) for s in range(8))
sr = H(marg(lambda k:k[:4]))-H(marg(lambda k:k[:3])) - pf
birch = H(marg(lambda k:(k[4],)+k[1:4]))-H(marg(lambda k:(k[4],)+k[1:3])) - pf
up = H(marg(lambda k:k[1:4]))-H(marg(lambda k:k[1:3])) - pf
print("pflip",pf,"SR quantity",sr,"valid Birch lower (k=3)",birch,"Birch upper (k=3)",up)
