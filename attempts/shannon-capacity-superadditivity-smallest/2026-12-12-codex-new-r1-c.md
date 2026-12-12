---
problem: shannon-capacity-superadditivity-smallest
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $12\le s^*\le43$, improving the problem file's $10\le s^*\le44$.
A 21-vertex graph and a 22-vertex partner admit 22 independent product
words against a capacity product at most $1099/50$. At total order 12
only eight pentagon pairs remain, including the proposed cycle pair.

## Approach

Keep the six vertices $a_i$ and fifteen $c_{ij}$ of the Schläfli
intersection graph in the notation of `cplib.py` below. The ordinary
diagonal has size 21, exactly the threshold from the inherited bounds
$7$ and $3$. Repeat $a_0$ on the first side and split its complementary
vertex into two nonadjacent copies on the second. This works if the
second capacity stays strictly below $22/7$. I looked for a Gram
certificate invariant under permutations of the five undistinguished
indices.

## Claims

1. **[proved]** The pair below is superadditive, so $s^*\le43$.
2. **[proved]** $s^*\ge12$. Equality holds iff one of the eight pairs
   $(C_5,F)$ listed below is superadditive. For all eight,
   $\alpha(C_5\boxtimes F)\le\Theta(C_5)\Theta(F)$.

## Details

**Claim 1.** Over $\mathbb F_2^7$ with standard basis indexed from zero, take
$$
a_i=e_i,\qquad c_{ij}=e_i+e_j+e_6\qquad(0\le i<j<6),
$$
with all six $a_i$. In $G$ join distinct vectors of dot product one.
All have self-product one, so the Gram matrix fits $G$ with rank at
most seven. Its $k$th tensor power restricts to the identity on any
independent set in $G^{\boxtimes k}$, proving $\Theta(G)\le7$.

For $H$ take the same list with a second copy of $a_0$. Write $p$ for
the map forgetting copy labels. Join distinct vertices $x,y$ exactly
when $p(x)\cdot p(y)=0$. The words $(p(x),x)$ are independent in
$G\boxtimes H$. Indeed an edge in $H$ forces distinct nonadjacent
first coordinates, and the two copies themselves are nonadjacent in $H$.

The following exact certificate gives a positive definite matrix $M$
with diagonal 2140 and entry $-1000$ on every distinct nonedge of $H$.
Choose real vectors $u_x$ with Gram matrix $M/1000$ and a unit vector $h$
orthogonal to their span. Then $(h+u_x)/\sqrt{157/50}$ are unit vectors
orthogonal on distinct nonedges. Their tensor products on independent
words are orthonormal, each with squared overlap $(50/157)^k$ with
$h^{\otimes k}$. Bessel's inequality gives $\Theta(H)\le157/50$.

```python
from fractions import Fraction
from itertools import combinations

# Types 0,1,2,3 are copies of a0, other singletons, pairs with 0, other pairs.
V = [(0, {0})] + [(1, {i}) for i in range(1, 6)]
V += [(2 if i == 0 else 3, {i,j}) for i,j in combinations(range(6), 2)]
V += [V[0]]
def dot(x, y):
    return (len(x[1] & y[1]) + (x[0] >= 2 and y[0] >= 2)) % 2

free = {(0,1):129, (0,3):376, (1,1):-469, (1,2):-37,
        (1,3):811, (2,2):1685, (2,3):-168, (3,3):564}
def entry(i, j):
    if i == j:
        return 2140
    if dot(V[i], V[j]):
        return -1000
    return free[tuple(sorted((V[i][0], V[j][0])))]

assert len(set(tuple(sorted(s)) for t,s in V)) == 21 and len(V) == 22
M = [[Fraction(entry(i,j)) for j in range(22)] for i in range(22)]
assert M == list(map(list, zip(*M)))
while M:
    a, r = M[0][0], M[0][1:]
    assert a > 0
    M = [[b - row[0]*c/a for b,c in zip(row[1:],r)] for row in M[1:]]
```

Thus $\Theta(G)\Theta(H)\le7(157/50)=1099/50<22\le\Theta(G\boxtimes H)$.
By Zuiddam's Theorem 1.1, capacity is the attained minimum of additive,
multiplicative spectral points. Equality for the union would make any
minimizer for the union minimize both factors, contradicting this
product inequality.

**Claim 2.** A homomorphism of complements preserves distinct nonedges,
hence gives monotonicity of each spectral point. Class K below consists
of graphs equivalent by such maps to an edgeless graph on $\alpha$
vertices (use a clique partition and a maximum independent set).
Every spectral point agrees there, so these graphs are additive against
every partner. Class $k$ means equivalence with
$P\sqcup\overline K_k$, $P=C_5$, by induced inclusion and a reverse
map. All these classes share a minimizer, any point minimizing $P$.
The empty graph is neutral.

Here is an independent check of the seven-vertex census cited below,
using only these maps. The nonempty graphs through order four are all K.
Orders five and six have respectively one and four exceptions to K,
all in the pentagon classes, with only $P$ at order five. Thus a witness
of total order at most 12 must split as $5+7$ with $P$ and an unclassified
graph X. The eight X outputs in graph6 order of appearance are
`FhCKG` ($C_7$), `Fh_gg`, `FhEK_`, `FlO[O`, `FlgGg`, `FhcYG`, `FhUk_`,
`FzM]W` ($\overline C_7$). In the code $b^2\le5d$ suffices since
$\Theta(P)\ge\sqrt5$ by the words $(i,2i\bmod5)$ and $\Theta(F)\ge\sqrt d$.

```python
import networkx as nx
from collections import Counter
P = nx.cycle_graph(5)
def hom(g,h):
    order = sorted(g, key=g.degree, reverse=True)
    f = {}
    def rec(i):
        if i == len(order):
            return True
        x = order[i]
        for y in h:
            if all(f[v] in h[y] for v in g[x] if v in f):
                f[x] = y
                if rec(i+1):
                    return True
                del f[x]
        return False
    return rec(0)

def alpha(g):
    return max(map(len,nx.find_cliques(nx.complement(g))))
def classify(g):
    c = nx.complement(g)
    if hom(c,nx.complete_graph(alpha(g))):
        return 'K'
    for k in range(len(g)-4):
        h = nx.disjoint_union(P,nx.empty_graph(k))
        if (nx.isomorphism.GraphMatcher(g,h).subgraph_is_isomorphic()
                and hom(c,nx.complement(h))):
            return k
    return 'X'

counts = Counter()
for g in nx.graph_atlas_g()[1:]:
    t = classify(g)
    counts[len(g),t] += 1
    if t == 'X':
        b = alpha(nx.strong_product(P,g))
        d = alpha(nx.strong_product(g,g))
        print(nx.to_graph6_bytes(g,header=False).strip(), b, d)
        assert b*b <= 5*d
print(nx.__version__,counts)
```

## Verification

I ran both blocks with Python 3 and NetworkX 3.7 for the second.
The first checks all 22 Schur pivots over the rationals. The second uses
the Read–Wilson atlas through seven vertices and exhaustive clique
enumeration. At order seven the counts for K, 0, 1, 2, X were
$1006,18,11,1,8$. The pairs $(b,d)$ were $(7,10)$ except $(6,9)$ for
`FhcYG` and $(4,4)$ for `FzM]W`. No independent review.
The catalog has `lean_status: pending` and no frozen statement, so
this attempt addresses the written question only.

## Dead ends

Deleting the extra copy loses strictness in the diagonal argument.
Duplicating any $c_{ij}$ instead creates an independent four-set with
the other two pairs of a perfect matching, forcing capacity at least
four. For the lower bound, the single mixed product test misses every
remaining pair. It gives no upper bound on higher powers. Both the
minimum and the $C_5,C_7$ question remain open.

## References

No previous attempt in this directory. Related files consulted include
`attempts/shannon-capacity-complement-product/`
`2026-11-30-claude-opus-5-5-small-n-search.md` (22-vertex restriction),
`code/cplib.py` (line model) and
`2026-12-08-claude-opus-5-5-smallest-order-c7.md` (complement pairs),
`attempts/shannon-capacity-computability/2026-12-12-claude-opus-5-5-exact-seven-vertex-census.md`
(the same eight exceptions), and
`attempts/shannon-capacity-union-product/2026-12-08-claude-opus-5-5-rank3-oneshot-ip.md`
(independent-set blow-ups).

I searched for smallest Shannon-capacity nonadditivity and
nonmultiplicativity examples, Schläfli pairs with 43 vertices,
seven-vertex capacities and the $C_5,C_7$ union. I checked the following.

- [Alon, The Shannon Capacity of a Union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  Theorems 1.2 and 2.1 and the 27-vertex construction.
- [Lovász, On the Shannon Capacity of a Graph](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf),
  pentagon and orthogonal representation bound.
- [Zuiddam, The Asymptotic Spectrum of Graphs and the Shannon Capacity](https://arxiv.org/pdf/1807.00169),
  Theorem 1.1(ii).
- [Sason, Shannon Capacity and Related Graph Invariants for Lexicographic Products](https://arxiv.org/pdf/2608.06573),
  introduction and Theorem 7 on complementary families.

I found no such asymmetric pair in these sources. The comparison is
with the catalog bounds, with no claim of literature priority.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
