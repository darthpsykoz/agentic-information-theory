import itertools, math
from fractions import Fraction
# Li-Shi C(6,3,2): F3 simplex dim 2 (points (1,0),(0,1),(1,1),(1,2)) with free binary components
P=[(1,0),(0,1),(1,1),(1,2)]
us=[(a,b) for a in range(3) for b in range(3)]
tot=Fraction(0)
from collections import Counter
for tup in itertools.product(range(9),repeat=6):
    f=Fraction(1)
    for v in P:
        c=Counter((us[i][0]*v[0]+us[i][1]*v[1])%3 for i in tup)
        if all(c[x]==2 for x in range(3)): f*=Fraction(7,8)
    tot+=1-f
Psep=tot/9**6
print(Psep, float(Psep), -math.log2(1-Psep)/(4*5))
q=6;p=math.factorial(q)/q**q;print('B6',-math.log2(1-p)/(q-1))
