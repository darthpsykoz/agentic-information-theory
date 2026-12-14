import sys, itertools, math
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); sys.argv=['x','--alarm','300']
import referee_certify_lower as R
from fractions import Fraction as Fr
J=os.path.join(HERE,'inputs.json')
m=3; n=6
num,den=R.load(J,m); nc=1<<m
F=R.Filter(num,den,m,True)
for z in [0,3,6,11]:
    c0,s0=z>>1,z&1
    py={}
    for xs in itertools.product([0,1],repeat=n):
        c=c0; px=Fr(1)
        for x in xs:
            p1=Fr(num[c],den); px*= p1 if x else 1-p1
            c=((c<<1)|x)&(nc-1)
        if px==0: continue
        for coins in itertools.product([0,1],repeat=n):
            s=s0; ys=[]
            for x,cn in zip(xs,coins):
                if s==x: y=s
                elif cn==0: y=s; s=x
                else: y=x
                ys.append(y)
            key=tuple(ys); py[key]=py.get(key,0)+px*Fr(1,2**n)
    def H(d): return -sum(float(p)*math.log2(float(p)) for p in d.values() if p>0)
    pm={}
    for k,v in py.items(): pm[k[:-1]]=pm.get(k[:-1],0)+v
    exact=H(py)-H(pm)
    rig=float(R.cond_entropy_lower(F,z,n))
    print(z, exact, rig, rig<=exact+1e-15, exact-rig)
