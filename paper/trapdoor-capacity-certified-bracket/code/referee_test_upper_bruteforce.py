import itertools, random
from fractions import Fraction
import numpy as np, sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from referee_verify_upper import expected_length_exact
k=4; n=1<<k
random.seed(1)
Lw=np.array([random.randint(0,1000) for _ in range(n)],dtype=np.int64)  # author layout y1 MSB
G0,G1=expected_length_exact(Lw,k)
def brute(b,x):
    # enumerate coins
    tot=Fraction(0)
    for coins in itertools.product([0,1],repeat=k):
        s=b; ys=[]; p=Fraction(1)
        for t in range(k):
            if s==x[t]: y=s; p*=Fraction(1,2)  # coin irrelevant: count both coins
            else:
                if coins[t]==0: y=s; s=x[t]
                else: y=x[t]
                p*=Fraction(1,2)
            ys.append(y)
        w=sum(ys[j]<<(k-1-j) for j in range(k))
        tot+=p*int(Lw[w])
    return tot
ok=True
for b in (0,1):
  for u in range(n):
    x=[(u>>j)&1 for j in range(k)]
    g=(G0 if b==0 else G1)[u]
    if Fraction(g, n)!=brute(b,x): ok=False; print('mismatch',b,u)
print('brute force ok' if ok else 'FAIL')
