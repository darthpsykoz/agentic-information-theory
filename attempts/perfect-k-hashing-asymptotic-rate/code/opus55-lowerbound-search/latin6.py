import itertools, math
q=6
perms=list(itertools.permutations(range(q)))
der=[p for p in perms if all(p[i]!=i for i in range(q))]
subsets=[frozenset(c) for r in range(1,q) for c in itertools.combinations(range(q),r)]
def score(cols):
    S=2
    for I in subsets:
        S+=len({frozenset(c[i] for i in I) for c in cols})
    return S
def rate(S,L): return -math.log2(1-math.factorial(q)*S/(2*q)**q)/(L*(q-1))
best=0
idp=tuple(range(q))
# L=3: cols id, a, b with a derangement, b derangement, b∘a^{-1} derangement
import random
for a in der:
    if a!=(1,2,3,4,5,0) and a.index(0)!=1: pass
res={}
# use canonical a: conjugacy reps suffice? relabel rows simultaneously conj: col perms all conjugated by same row perm -> keep id. so a up to conjugacy
reps={}
for a in der:
    ct=tuple(sorted(len(c) for c in []))
def cycletype(p):
    seen=set();ct=[]
    for i in range(q):
        if i in seen: continue
        j=i;l=0
        while j not in seen: seen.add(j); j=p[j]; l+=1
        ct.append(l)
    return tuple(sorted(ct))
seen=set()
for a in der:
    ct=cycletype(a)
    if ct in seen: continue
    seen.add(ct)
    for b in der:
        if any(a[i]==b[i] for i in range(q)): continue
        S=score([idp,a,b])
        if S>best: best=S; print(3,S,rate(S,3),a,b)
