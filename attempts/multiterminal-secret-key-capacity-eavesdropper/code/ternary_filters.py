"""Single-round partition filters for the ternary source (X, Y, X+Y; Eve X-Y over GF(3)), followed by
secure omniscience in each announced cell (key >= H(U|Z,cell) - R_CO(cell)). Exhaustive over the
5^3 triples of partitions of GF(3). Rates in bits."""
import itertools, math
from collections import defaultdict
q=3
pts=[(x,y) for x in range(q) for y in range(q)]
def obs(x,y): return (x, y, (x+y)%q)
def Z(x,y): return (x-y)%q
def H(dist):
    t=sum(dist.values()); return -sum(v/t*math.log2(v/t) for v in dist.values() if v>0)
def Hcond(support, fA, fB):  # H(fA|fB) uniform on support
    j=defaultdict(int); m=defaultdict(int)
    for p in support: j[(fA(p),fB(p))]+=1; m[fB(p)]+=1
    return H(j)-H(m)
def rco(support):
    # CN LP: min sum R_i s.t. sum_{i in B} R_i >= H(X_B|X_Bc) for B proper nonempty
    import scipy.optimize as so
    m=3; cons=[];b=[]
    for r in range(1,m):
        for B in itertools.combinations(range(m),r):
            Bc=[i for i in range(m) if i not in B]
            h=Hcond(support, lambda p:tuple(obs(*p)[i] for i in B), lambda p:tuple(obs(*p)[i] for i in Bc))
            cons.append([-1 if i in B else 0 for i in range(m)]); b.append(-h)
    res=so.linprog([1]*m,A_ub=cons,b_ub=b,bounds=[(0,None)]*m)
    return res.fun
parts=[]
def setparts(s):
    if not s: yield []; return
    f=s[0]
    for p in setparts(s[1:]):
        for i in range(len(p)):
            yield p[:i]+[[f]+p[i]]+p[i+1:]
        yield [[f]]+p
P=list(setparts([0,1,2]))
best=(0,None)
for p1,p2,p3 in itertools.product(P,repeat=3):
    cell=lambda part,v: [i for i,c in enumerate(part) if v in c][0]
    groups=defaultdict(list)
    for (x,y) in pts:
        o=obs(x,y); groups[(cell(p1,o[0]),cell(p2,o[1]),cell(p3,o[2]))].append((x,y))
    tot=0
    for g,sup in groups.items():
        hz=Hcond(sup, lambda p:p, lambda p:Z(*p))
        k=hz-rco(sup)
        if k>1e-12: tot+=len(sup)/9*k
    if tot>best[0]+1e-12: best=(tot,(p1,p2,p3)); print(tot,p1,p2,p3)
print("best",best)
