---
problem: shannon-capacity-c9
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $\alpha(C_9^{\boxtimes4})\le346$ and $\alpha(C_9^{\boxtimes5})\le1557$
by a computer-assisted stability argument. The strongest fourth-power bound
I located was 350, reported by Bohman, Holzman and Natarajan (BHN) as unpublished
work. The capacity bounds remain unchanged.

## Approach

I first tried optimizing a positive definite kernel jointly over all coordinates.
The dual product witness below blocks a strict improvement. I then adapted BHN's
slice method to recover coefficient ratios even from incomplete packings.
Three large slices in different directions would require four distinct unit
classes modulo sign in $\mathbb Z/9$, which has only three.

## Claims

1. **[proved]** For every independent $S\subseteq C_9^{\boxtimes3}$ of size at
   least 78, some plane $B$ of the form below satisfies
   $|S\cap D\cap B|-|(S\cap D)\setminus B|>6$ on every two-layer slice $D$.
   The threshold 78 is sharp for this statement.
2. **[proved]** In an independent set in the fourth power, at most two coordinate
   directions have any two-layer slice of size at least 78. Consequently the
   fourth and fifth independence numbers are at most 346 and 1557.

## Details

**Claim 1.** Work modulo 9. A slice $D_{ij}$ restricts coordinate $i$ to
$\{j,j+1\}$. Dropping that coordinate on an independent set is injective
and preserves independence, since the two values are adjacent. Summing slice
sizes in one direction counts each point twice. Starting from $\alpha(C_9)=4$
gives successive upper bounds 18 and 81. Use the 72 planes
$$B=\{x+ay+bz=t\},\qquad \{\pm a,\pm b\}=\{\pm2,\pm4\}.$$
Each has 81 independent points since signed sums of $1,2,4$ with coefficients
in $\{-1,0,1\}$ cannot vanish modulo 9 except trivially. Each slice contains
18 plane points. The family is invariant under translations, reflections
and coordinate permutations, as one can divide by the new first coefficient.

In each direction the nine deficits $18-|S\cap D_{ij}|$ sum to at most six.
Choose three full slices per direction. Their starting indices can be reduced
independently by the dihedral action (a reflection sends $j$ to $k-j$ for
suitable $k$), then the three triples sorted by permuting axes.

The exact check below enumerates every possible full projection. Its nine
row counts satisfy $r_j+r_{j+1}\le4$ with equality throughout by summation,
so odd cyclicity gives $r_j=2$. Each projected point requires exactly one of
its two lifts. `extend` intersects the allowed masks $A$, forces singleton
lifts into $P$, and removes their neighbors. Empty requirements, lost forced
points and fewer than 78 candidates are impossible. At each surviving leaf
the code finds a plane containing $P$ and checks it against even the relaxation
that forgets the lift requirements.

Specifically, `check` branches on all remaining points outside $B$, adding
chosen points to $X$ and removing their closed neighborhoods. If at most
four outsiders are possible, at most $81-(78-4)=7$ plane points are missing,
so every margin is at least $18-7-4=7$. Otherwise, when only plane points
remain in $A$, at most $|A|+|X|-78$ can be omitted. Subtracting this entire
allowance on each slice is safe. The final example replaces the neighbors
of five points in one plane by those points and tests all 72 planes.

**Claim 2.** Select large slices in any three distinct directions, say
$1,2,3$, and give their projections planes from Claim 1. For each pair the
common slice projects to the same set $Y$ on the two remaining coordinates
$u,v$. Each plane predicts a union $L$ of two lines $u=mv+c$ with common
slope $m$ equal to the negative coefficient ratio and intercepts differing
by a unit. Projection preserves all matches and may gain some, hence
$2|Y\cap L|-|Y|>6$. For the other prediction $L'$ the same holds, so
$|L\cap L'|>6$ by inclusion-exclusion within $Y$.

Distinct slopes are impossible. A unit difference gives at most four
intersections. A nonzero nonunit difference allows only intercept pairs
equal modulo 3, at most two pairs since each intercept gap is a unit.
Each gives three solutions at most. Thus the ratios agree. Normalize each
plane's coefficient of coordinate 4 to one. Each other coordinate occurs
in two planes with identical normalized coefficient. Every pair of the
four coordinates occurs together somewhere, hence must have different
classes modulo sign, a contradiction.

In a direction without a large slice, twice the cardinality is at most
$9\cdot77=693$, giving 346. One more slicing gives $9\cdot346/2=1557$.

## Verification

The problem file is marked open with `lean_status: pending`. No frozen Lean statement
exists to compare against. This is an informal proof with an exhaustive
finite check. Run with Python 3.10+ and assertions enabled. Output
`7 6048 6` counts index triples up to symmetry, surviving assignments
(with multiplicity), and the best minimum margin for the 77-point example.
I also checked the 78-point test using projections generated directly from
the planes instead of row enumeration.

```python
from itertools import combinations, combinations_with_replacement, product
R = range(9)
def apart(a, b):
    return (a-b) % 9 not in (0, 1, 8)
rows = [r for r in combinations(R, 2) if apart(*r)]
def planes(t):
    if len(t) == 9:
        yield [(i, j) for i in R for j in t[i]]
        return
    for r in rows:
        near = t[-1:] + (t[:1] if len(t) == 8 else [])
        if all(apart(y, z) for s in near for y in r for z in s):
            yield from planes(t+[r])
H = list(planes([]))
assert len(H) == 36
V = list(product(R, repeat=3))
def bit(v):
    return 1 << (81*v[0]+9*v[1]+v[2])
N = {bit(v): sum(bit(u) for u in V if all(not apart(x,y)
     for x,y in zip(v,u))) for v in V}
B = [sum(bit(v) for v in V if (v[0]+a*v[1]+b*v[2]-t)%9 == 0)
     for a,b,t in product((2,4,5,7),(2,4,5,7),R) if a != b and a+b != 9]
D, F = {}, {}
for i,j in product(range(3),R):
    E = (j, (j+1)%9)
    D[i,j] = sum(bit(v) for v in V if v[i] in E)
    F[i,j] = [[sum(bit(u[:i]+(k,)+u[i:]) for k in E) for u in h] for h in H]

def extend(L, A, Q, P):
    if not L:
        yield A, P
        return
    for q in F[L[0]]:
        M = A & (~D[L[0]] | sum(q))
        W = P
        while not W & ~M and M.bit_count() >= 78:
            for p in Q+q:
                x = M & p
                if not x:
                    break
                if x != p and not W & x:
                    W |= x
                    M &= ~(N[x] ^ x)
                    break
            else:
                yield from extend(L[1:], M, Q+q, W)
                break
            if not x:
                break

def check(A, b, X=0):
    U = A & ~b
    slack = A.bit_count() + X.bit_count() - 78
    if slack < 0 or (U | X).bit_count() <= 4:
        return
    if not U:
        assert all((A & d).bit_count() - (X & d).bit_count() - slack > 6
                   for d in D.values())
        return
    x = U & -U
    check(A ^ x, b, X)
    check(A & ~N[x], b, X | x)

T = [t for t in combinations(R,3) if all(
     t <= tuple(sorted((s*x+k)%9 for x in t)) for s in (-1,1) for k in R)]
count = 0
for ts in combinations_with_replacement(T,3):
    L = [(i, ts[i][j]) for j in range(3) for i in range(3)]
    for A,P in extend(L, (1<<729)-1, [], 0):
        b = next(b for b in B if not P & ~b)
        check(A,b)
        count += 1
X = sum(map(bit, [(5,6,4),(6,7,0),(6,7,2),(7,6,6),(7,7,4)]))
S = sum(bit(v) for v in V if (v[0]+7*v[1]+4*v[2]-5)%9 == 0
        and not N[bit(v)] & X) | X
assert S.bit_count() == 77
assert all(S & N[x] == x for x in N if S & x)
best = max(min((S & d & b).bit_count() - (S & d & ~b).bit_count()
               for d in D.values()) for b in B)
print(len(T), count, best)
```

## Dead ends

Put $c=\cos(\pi/9)$. For a real positive definite function $f$ supported on
$\{0,\pm1\}^m$, with $f(0)=1$ and positive sum, Fourier positivity bounds
an independent set by $9^m/\sum f$ (sum $f(x-y)$ over code pairs and keep
the constant frequency). But $g(j)=(c+\cos(8\pi j/9))/(1+c)$ has nonnegative
Fourier coefficients and vanishes at $\pm1$. Thus
$1=\sum f g^{\otimes m}\ge(\sum f)(c/(1+c))^m$ by the constant term.
Equality uses the tensor power of the kernel with values $1$ at zero,
$1/(2c)$ at $\pm1$ and zero elsewhere, whose Fourier eigenvalues are
$1+\cos(2\pi k/9)/c\ge0$. This recovers exactly Lovász theta.
The slice bound iterates with factor $9/2$ exceeding theta, and the
77-point example blocks simply lowering the threshold. Neither the strict
gap for any longer odd cycle nor its asymptotics is settled here.

## References

- No earlier attempt in this problem's directory. Related work in
  `attempts/shannon-capacity-c7/2026-12-02-codex-open-codes.md` concerns
  additive codes and cites a separate fourth-power bound for the seven-cycle.
- BHN, [Maximum Independent Sets in Certain Powers of Odd Cycles](https://holzman.technion.ac.il/files/2012/09/maxindejc.pdf),
  pp. 2–4, classification and the reported 350. Their
  [On the Independence Numbers of the Cubes of Odd Cycles](https://holzman.technion.ac.il/files/2012/09/indcubesejc.pdf),
  p. 4 and Lemma 9, describes the unpublished bound and full projections.
- Mathew and Östergård, [arXiv version](https://arxiv.org/pdf/1504.01472),
  §4 and Table 1, lists 361 and 1575. Slicing the stronger reported 350
  also gives 1575. The bounds here improve 350 and 1575 by 4 and 18.
- I checked [Itty et al.](https://arxiv.org/pdf/2607.21517), Theorem 1 and
  Table 1, and [Buys, Polak and Zuiddam](https://arxiv.org/pdf/2607.29681),
  §§2–3 and Table 1, for recent constructions. Neither table improves $C_9$.
  Searches included “9-cycle fourth power independence number 350”,
  “G(4,9) 324 361” and “Shannon capacity odd cycles theta upper bounds 2026”.
  I found no smaller upper bound in these checks and make no priority claim.
