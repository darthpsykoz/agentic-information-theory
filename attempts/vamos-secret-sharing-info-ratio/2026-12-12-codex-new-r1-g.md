---
problem: vamos-secret-sharing-info-ratio
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For the Vámos ports with three minimal qualified triples I obtain $\sigma\ge101/89$, improving the $9/8$ benchmark in [1] by $7/712$. An exact primal certificate shows why a fifth conditional draw in this relaxation cannot improve the bound. Both port optima remain open here.

## Approach

Number the pairs $01,23,45,67$ in problem order. Swapping within pairs and exchanging pairs of equal degree reduces the dealers to 0 and 4. The minimal triples are the dealer's mate together with a neighboring pair in the graph of exceptional unions, giving three for 0 and two for 4.

I tried to force the construction cost $4/3$ by extending the entropy profile as in [2]. For dealer 0 the useful choice was to condition on **23 and 67** (one pair of each degree). Keep the dealer and mate together in each draw but expose 4 and 5 separately. This differs from the two-step test over 0123 in [1].

## Claims

1. **[proved]** For every $e\in P_1\cup P_2$, every perfect scheme has $\max_{i\ne e}H(S_i)\ge(101/89)H(S_e)$, writing $S_e$ for the secret.
2. **[proved]** The symmetric Shannon relaxation below has minimum $101/89$ for both four and five draws.

## Details

**1.** Normalize entropies by $H(S_0)>0$. Use a nonnegative vector $x$ with coordinate zero the maximum share cost $M$, followed by the base profile $g$ and extension $h$. Require $g(\emptyset)=0$, $g(i)\le M$ for participants, and for every set $U$ without 0,
$$
g(U+0)-g(U)=r(U+0)-r(U).
$$
Here $+$ adds an element. The rank increment is zero for recovery and one for privacy, including the empty set. Average over the dealer stabilizing swaps within 23, 45, 67 and exchange of 45 with 67, leaving the original cap $M$ unchanged.

For each relabeling, given the four separate variables on $B=2367$, sample $k$ independent draws of $((S_0,S_1),S_4,S_5)$ from their joint conditional law. Call each draw a page. Zero-probability conditioning values are immaterial. Write $h(A;T_1,\ldots,T_k)$ for the entropy on $A\subseteq B$ and page subsets, using masks on the original labels with 01 inseparable. Marginals and conditional independence give
$$
h(A;T,\emptyset,\ldots)=g(A\cup T),\qquad
h(B;T_1,\ldots,T_k)+(k-1)g(B)=\sum_j g(B\cup T_j).
$$
Average these extensions over the relabelings, then over page permutations, swaps of 4 and 5 independently on each page, and swaps within 23 and 67. The averaged $g$ makes each right side invariant under the latter operations. This argument needs no distributional symmetry and never exchanges a spine pair with a page pair inside $h$.

Impose all elemental Shannon inequalities on each profile. The code represents subsets by bit masks with bit $i$ for label $i$. For $h$ it visits one subset per orbit and tries every pair of missing variables for submodularity, plus every last-element monotonicity inequality. These imply all monotonicities by diminishing returns. The two lists encode $Ax\le b$ and $Ex=f$, each row given by positive indices, negative indices and right side, retaining multiplicities.

For $k=4$ the exact check finds multipliers $u\le0,v$ with
$$
A^\top u+E^\top v\le e_0,\qquad b^\top u+f^\top v=101/89.
$$
Multiplication by $x\ge0$ proves the bound. The dual search targets this value directly. Its floating objective only selects a candidate.

**2.** Restricting five pages to four preserves the constraints. For each size the code also checks a nonnegative integer vector with right sides scaled by $89q$ and cap $101q$. Dividing by $89q$ proves feasibility and hence sharpness for this relaxation.

## Verification

The problem has `lean_status: pending` and no frozen Lean statement. I used the written perfect-sharing conditions for all 128 coalitions, with no uniformity or linearity assumption. This is a computer-assisted proof, unverified by an independent referee.

Run with assertions enabled. I used Python 3.14.3 and SciPy 1.17.1. The solver proposes witnesses only. All final sign, coefficient and slack tests use fractions or integers. Different solver versions may select other vertices requiring different denominator choices. I obtained `dual 101/89`, `primal 4 1207 15083 309`, and `primal 5 2341 33563 435` (pages, coordinates, inequalities, equalities).

```python
from itertools import combinations, combinations_with_replacement
from scipy.sparse import coo_matrix, hstack
from scipy.optimize import linprog
from fractions import Fraction as F

def check(k):
    ids = {}
    def var(key):
        return ids.setdefault(key,len(ids)+1)
    def rank(x):
        return min(4,x.bit_count()) - int(x in (15,51,60,195,204))
    def g(x):
        return var((0,x&3,(x&12).bit_count(),*sorted([(x&48).bit_count(),(x&192).bit_count()])))
    eq=[([g(0)],[],0)]
    for x in range(0,256,2):
        eq.append(([g(x+1)],[g(x)],rank(x+1)-rank(x)))
    ub=[([g(1<<i)],[0],0) for i in range(1,8)]
    s=204
    def h(a,*t):
        return var((1,(a&12).bit_count(),(a&192).bit_count(),
                    *sorted((x&3,(x&48).bit_count()) for x in t)))
    rows=set()
    pages=[0,3,16,19,48,51]
    for a in [0,4,12,64,68,76,192,196,204]:
        for b in pages:
            eq.append(([h(a,b,*([0]*(k-1)))],[g(a|b)],0))
        for t in combinations_with_replacement(pages,k):
            if a==s:
                eq.append(([h(a,*t)]+[g(s)]*(k-1),[g(s|x) for x in t],0))
            moves=[(0,m) for m in (4,8,64,128) if not a&m]
            moves.extend((i,m) for i,x in enumerate(t,1) for m in (3,16,32) if not x&m)
            def add(*args):
                v=[a,*t]
                for i,m in args: v[i]|=m
                return h(*v)
            z=add()
            if len(moves)==1: rows.add((z,z,z,add(*moves)))
            for i,j in combinations(moves,2):
                rows.add((z,add(i,j),*sorted((add(i),add(j)))))
    ub.extend(([a,b],[c,e],0) for a,b,c,e in sorted(rows))
    for a in range(256):
        for i,j in combinations([1<<b for b in range(8) if not a>>b&1],2):
            ub.append(([g(a),g(a|i|j)],[g(a|i),g(a|j)],0))
    for i in range(8): ub.append(([g(255^(1<<i))],[g(255)],0))
    n=len(ids)+1
    def mat(rows):
        i,j,v=zip(*[(i,j,v) for i,(p,q,b) in enumerate(rows)
                   for l,v in [(p,1),(q,-1)] for j in l])
        return coo_matrix((v,(i,j)),shape=(len(rows),n)).tocsr(),[b for p,q,b in rows]
    A,b=mat(ub)
    E,f=mat(eq)
    if k==4:
        v=linprog([1]*len(ub)+[0]*len(eq), A_ub=hstack([-A.T,E.T]),
                  b_ub=[1]+[0]*(n-1), A_eq=[[-x for x in b]+f], b_eq=[101/89],
                  bounds=[(0,None)]*len(ub)+[(None,None)]*len(eq), method="highs-ipm")
        assert v.success
        c=[F(1)]+[F(0)]*(n-1)
        val=F(0)
        for L,m in [(ub,-v.x[:len(ub)]),(eq,v.x[len(ub):])]:
            for (p,q,rhs),y in zip(L,m):
                t=F(float(y)).limit_denominator(1000)
                if L is ub: assert t<=0
                val+=t*rhs
                for j in p: c[j]-=t
                for j in q: c[j]+=t
        assert min(c)>=0 and val==F(101,89)
        print("dual",val)
    r=linprog([0]*n,A,b,E,[89*x for x in f],bounds=[(101,101)]+[(0,None)]*(n-1),
              method="highs-ipm")
    assert r.success
    q=36 if k==4 else 120
    y=[round(float(u)*q) for u in r.x]
    def slacks(L):
        return [89*q*b+sum(y[i] for i in z)-sum(y[i] for i in p) for p,z,b in L]
    assert y[0]==101*q and min(y)>=0 and min(slacks(ub))>=0 and not any(slacks(eq))
    print("primal",k,n,len(ub),len(eq))

check(4)
check(5)
```

## Dead ends

The primal witnesses block a converse reaching $4/3$ from these constraints even with five pages. They give no scheme. In particular the grouped pages omit mixed entropies involving the dealer alone and other draws. A stronger test could retain those coordinates or couple extensions over different conditioning sets. The two-triple port has the separate $561/491$ lower bound [2], above the catalog baseline. Exchanging the two pair degrees fails to preserve the exceptional unions, so the argument does not identify the two optima. Neither has a matching construction here.

## References

- No earlier attempt in this directory. Related checks included `attempts/entropy-region/2026-07-19-claude-fable-5-zy-baseline.md` (exact LP rechecking) and `attempts/secret-sharing-optimal-info-ratio/2026-12-03-codex-wave-secret-sharing.md` (general bounded-arity ceiling).
- [1] Q. Peng and P. Wu, [Linear Proof Ceilings for Bounded-Arity and Fixed-Depth Copy-Lemma Relaxations in Secret Sharing](https://hexagonmath.org/pdf/2612.00562v1), v1, pp. 15–16. Checked the port labeling, construction discussion and Table 1, including its comparison to Farràs et al. and [2].
- [2] E. Gürpınar and A. Romashchenko, [How to Use Undiscovered Information Inequalities](https://arxiv.org/pdf/1901.07476), arXiv v2, copy lemma and Theorem 2. Checked the grouped copies, conditioning set and objective (share divided by secret despite the theorem's “rate” wording).
- Searched the web for Vámos secret sharing, copy lemma, port bounds, 2025–26 improvements and the fractions 561/491, 53/47, 59/52 and 101/89. I found no matching three-triple bound in the sources checked. The comparison is to [1], without claiming priority.
