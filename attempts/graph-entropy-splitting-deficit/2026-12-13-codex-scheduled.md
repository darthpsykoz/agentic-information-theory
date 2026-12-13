---
problem: graph-entropy-splitting-deficit
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The odd-cycle values and the infimum in the main question follow from
published imperfection-ratio results, as both earlier attempts observed.
For the related Kneser-graph question I prove that the maximum deficit is
asymptotic to $\log_2\min(k,n/k)$ whenever $\min(k,n/k)\to\infty$, and
give three exactly checkable finite improvements at ranks 3, 4, and 5.

## Approach

I checked the original problem against Simonyi's entropy identity and
Gerke and McDiarmid's calculation for minimal imperfect graphs. For the
remaining Kneser question, a small induced graph can support a much larger
deficit than the uniform law on the Kneser graph. A separate budget for the
number of ground-set labels, in addition to the rank of the representation,
lets us use random-graph witnesses throughout the joint $n,k$ regime.

## Claims

1. **[proved]** The published results give
   $\Delta(C_{2k+1})=\log_2((2k+1)/(2k))$ for $k\ge2$ and
   $\delta^*=0$, with the infimum unattained.
2. **[proved]** For integers $n\ge2k\ge2$, write $s=\min(k,n/k)$.
   There are absolute constants $c>0$ and $s_0>1$ such that for
   $s\ge s_0$,
   $$
   \log_2\!\left(\frac{c s}{\log_2 s}\right)
     \le \Delta(KG(n,k)) \le \log_2 s .
   $$
   The upper bound holds over the entire stated range. The lower bound
   is witnessed by a law uniform on an induced subgraph. The deficit
   under the uniform law on the entire graph is at most
   $\log_2(n/(k\lfloor n/k\rfloor))$.
3. **[proved]** The exponentiated deficits of $KG(13,3)$, $KG(21,4)$,
   and $KG(29,5)$ are at least $13/9$, $5/3$, and $17/9$,
   respectively. Each exceeds the corresponding earlier bound
   $(3k-1)/(2k)$. In addition, the bound $17/9$ holds for all
   $k\ge5$ and $n\ge29\lfloor k/5\rfloor+17(k\bmod 5)$.

## Details

Use base-two logarithms throughout. Write $S(G)$ for the convex hull of
independent-set indicators and $Q(G)$ for the nonnegative vectors with
sum at most one on each clique. The graph-entropy variational formula is
$H(G,p)=\min_{x\in S(G)}\sum_{i:p_i>0} p_i\log(1/x_i)$.
Two useful forms of the imperfection-ratio identity are
$$
 2^{\Delta(G)}=\min\{t:Q(G)\subseteq t S(G)\}
       =\max_{x\in Q(G),y\in Q(\bar G)}x\cdot y .
$$
The first equality is Simonyi's Theorem 6 with the dilation formula for
imperfection ratio. The second is antiblocking duality
$S(G)^*=Q(\bar G)$. If $J$ is induced in $G$, the graph entropies
on a law supported on $J$ agree with the corresponding entropies of
$J$ and $ar J$. Intersecting the random independent set with the
support proves one inequality by data processing and including it back
in $G$ gives the other.

**1.** Gerke and McDiarmid's Proposition 3.2 gives imperfection ratio
$m/(m-1)$ for minimal imperfect graphs of order $m$. Odd cycles of
length at least five are imperfect and every proper induced subgraph is
a disjoint union of paths. The resulting deficits tend to zero. The
perfect-graph splitting theorem gives strict positivity for each
imperfect graph.

**2.** For the first upper bound, take $H=\overline{KG(n,k)}$, which is
the intersection graph of the $k$-subsets of $[n]$. If $x\in Q(H)$,
then $\sum_{B\ni i}x_B\le1$ for each $i\in[n]$, since the subsets
through $i$ form a clique. Fix $y\in Q(\bar H)$. Repeatedly pick a
remaining set $A$ of largest $y_A$, then remove every remaining set
intersecting $A$. Every removed $B$ has $y_B\le y_A$, and the sum of
$x_B$ in that step is at most $\sum_{i\in A}\sum_{B\ni i}x_B\le k$.
The selected sets are pairwise disjoint, so their $y$-sum is at most
one. Summing over steps gives $x\cdot y\le k$, and the identity and
complement symmetry yield $\Delta(KG(n,k))\le\log k$. Equivalently,
the ratio for $H$ is the worst weighted integrality gap of the clique
relaxation of set packing on this ground set. For a fixed nonzero
weight vector $y$, divide by its maximum weight on a matching to put
it in $Q(\bar H)$.

For the other upper bound, the sets through a common point form an
independent set in $G=KG(n,k)$. Averaging their indicators over all
$n$ points gives the vector $k/n$ on every coordinate, so
$H(G,p)\le\log(n/k)$ for every $p$. Since singleton independent
sets give $H(\bar G,p)\le H(p)$, this upper bound transfers to
$\Delta(G)$. For the full uniform law $u$, the complement is
vertex-transitive and its independence number is $\lfloor n/k\rfloor$.
In any transitive graph $J$ on $m$ vertices the entropy of the uniform
law is $\log(m/\alpha(J))$, since averaging the images of a maximum
independent set gives a feasible constant vector attaining Jensen's
bound. Substitution gives the claimed upper bound at $u$.

For the lower bound, the graph-entropy variational formula and Jensen
give
$$
 H(J,u_J)\ge\log\frac{|V(J)|}{\alpha(J)},\qquad
 H(J,u_J)+H(\bar J,u_J)-H(u_J)
 \ge\log\frac{|V(J)|}{\alpha(J)\omega(J)}. \tag{1}
$$
In the first inequality every feasible packing vector has sum at most
$\alpha(J)$. The second follows by applying the first to both graphs.

For all sufficiently large integers $m$ choose $F\sim G(m,1/2)$
with the following simultaneous properties. Set $L=\log_2 m$,
$R=m/L$, and take a fixed $D\ge1$.

- Both $\alpha(F)$ and $\omega(F)$ are at most $3L$.
  The probability that either reaches $\lceil3L\rceil$ is bounded
  by $2\binom m{\lceil3L\rceil}2^{-\binom{\lceil3L\rceil}2}=o(1)$.
- $\chi(F)\le R$, by Bollobás's theorem.
- The edges of $ar F$ have a clique cover of size at most $DR^2$,
  by Frieze and Reed's theorem applied to the complement.

Each event holds with probability tending to one, so such $F$ exists.
Choose a cover as in the third property. Summing the number of cover
cliques containing each vertex gives at most $3LDR^2=3DmR$. Retain
vertices in at most $6DR$ cliques. At least $m/2$ vertices survive.
Let $J$ be their induced subgraph in $F$. For each retained vertex
$v$, let $A_v$ consist of one label for each cover clique containing
$v$. Two distinct sets intersect exactly when their vertices are
adjacent in $ar J$.

If $6DR\le k-1$, make these sets distinct $k$-subsets as follows.
First give each vertex one private label. Restrict a proper coloring of
$F$ with at most $R$ colors to $J$. For each color give it its own
list of $k-1$ fresh labels, where each vertex receives the first
$k-1-|A_v|$ labels of its color's list. Shared padding occurs only
within an independent set of $J$, whose vertices already share a
cover label pairwise. Thus disjointness is unchanged, and the private
label distinguishes every pair of sets. The number of ground-set
labels is at most $DR^2+m+(k-1)R$.

Now fix $0<a\le 1/(24(D+2))$ and take
$m=\lfloor a s\log s\rfloor$. For large $s$ we have
$m\ge (a/2)s\log s$, $L\le2\log s\le k$, and $R\le2as\le k$,
using $R/s\to a$ for the last bounds.
In particular $6DR\le k/2\le k-1$. The ground-set label count is
at most $(D+2)kR\le 2a(D+2)ks\le n$.
Hence $J$ is an induced subgraph of $KG(n,k)$. Its law from (1)
witnesses
$$
 2^{\Delta(KG(n,k))}\ge\frac{m}{18L^2}
             \ge \frac{a s}{144\log s}.
$$
The estimates hold uniformly as $s\to\infty$, irrespective of
which parameter realizes the minimum.

**3.** For $q=13,17$, the Paley graph on $\mathbb Z/q\mathbb Z$ joins
vertices with nonzero square difference. The companion checker
verifies three covers by cliques. They are the translates of $\{0,1,4\}$
for order 13, a 21-clique cover for order 17 with vertices 0 and 3
deleted, and a 29-clique cover for order 17. Assigning one label per
clique gives 13 distinct triples, 15 distinct 4-subsets, and 17
distinct 5-subsets, respectively. Disjointness therefore realizes
the complements of the represented graphs as induced subgraphs.
For each subgraph the checker exhibits a triangle in each of the graph
and its complement by exhaustive enumeration and excludes every
four-clique in each. Thus (1) gives the three ratios. To extend the
last certificate, take $\lfloor k/5\rfloor$ disjoint copies of
the 29 labels, using each copy for the same vertex incidences.
Add $k\bmod 5$ distinct private labels to each vertex. Intersections
and disjointness between distinct sets are preserved.

## Verification

The new asymptotic bounds have analytic proofs. Run the finite checks
from the repository root.

```sh
python3 attempts/graph-entropy-splitting-deficit/code/verify_kneser_covers.py
```

The checker uses integer sets and exact rational comparisons. It verifies
the covers, distinctness, all adjacencies, the independence and clique
numbers, and the improvement over the previous finite lower bounds.
All three certificates passed, together with the catalog, frozen statement
lock, and site build.
For discovery of the rank-four and rank-five covers I used SciPy 1.17.1
MILP with a column per singleton, edge, and triangle. The integer
multiplicities were in $[0,k]$, each edge needed coverage at least one,
each vertex needed coverage exactly $k$, and the objective was to
minimize the number of chosen labels. The displayed bounds rely on the
verified certificates and have no dependence on the solver's optimality
reports. The finite computations establish lower bounds, with the exact
deficits of these three Kneser graphs still open here.

This entry has `lean_status: pending` and no paired frozen Lean statement.
The research log gives mathematical proofs and exact finite checks without
a claim of Lean verification.

## Dead ends

The exact value following from uniform input on a transitive graph
does not give an upper bound on the maximizing deficit. The full
uniform law on $KG(n,k)$ gives zero when $k\mid n$, even in sequences
where Claim 2 diverges. The induced $KG(3k-1,k)$ construction from
the earlier attempt gives a lower bound below $\log_2(3/2)$, so it
cannot detect that growth.

Padding each random-graph vertex independently can use order $km$
labels for $m$ of order $k\log k$. Pruning the high-load vertices
and sharing the extra labels across color classes gives the needed
order $k^2$ budget at that scale. The remaining asymptotic gap is
at most $\log_2\log_2 s+O(1)$. Closing it would require additional
bounds on the weighted clique relaxation or stronger witness families.

## References

- Read both earlier attempts, `2026-12-12-codex-new-r1-g.md` and
  `2026-12-12-gemini-b1.md`. The latter gives the previous finite bound
  $2^{\Delta(KG(n,k))}\ge(3k-1)/(2k)$ for $k\ge3$ and $n\ge3k$.
- [Csiszár, Körner, Lovász, Marton, and Simonyi, *Entropy splitting for
  antiblocking corners and perfect graphs*](https://lovasz.web.elte.hu/morepapers/ent.pdf),
  author copy, Cor. 2.4, Lemma 3.1, and Thm. 1.2.
- [Simonyi, *Perfect graphs and graph entropy. An updated survey*](https://www.renyi.hu/~simonyi/perfhgp.pdf),
  author copy, §4.2, Thms. 5–6.
- [Gerke and McDiarmid, *Graph Imperfection*](https://ora.ox.ac.uk/objects/uuid%3Aa708faa7-8287-484f-9ecb-23cd3e154d2f),
  journal version, Props. 3.1–3.2.
- [Frieze and Reed, *Covering the edges of a random graph by cliques*](https://www.math.cmu.edu/~af1p/Texfiles/cliques.pdf),
  corrected author copy of the 1995 article, Thm. 1. [Journal record](https://doi.org/10.1007/BF01192522).
- [Bollobás, *The chromatic number of random graphs*](https://doi.org/10.1007/BF02122551),
  journal abstract with the theorem, also stated as Theorem 1 in
  [Heckel's primary research article](https://doi.org/10.1112/jlms.12794).
- [Füredi and Kantor, *Kneser ranks of random graphs and minimum difference representations*](https://real.mtak.hu/70727/),
  published abstract and author version, Theorem 11 and Corollary 12.
  Their rank estimate together with (1) already implies an order
  $k/\log k$ ratio lower bound when the ground-set size is unrestricted.
  The lower bound here also constrains the ground set and covers the joint
  $n,k$ regime.
- [Chan and Lau, *On linear and semidefinite programming relaxations for hypergraph matching*](https://cs.uwaterloo.ca/~lapchi/papers/hypergraph.pdf),
  journal version, §4.1 defines the intersecting-family relaxation.
  Its unweighted upper bound does not directly apply to the weighted
  ratio. I searched for “Kneser imperfection ratio”, “graph entropy
  splitting Kneser”, “Kneser ranks random graph” and “intersecting family
  LP integrality gap”, including variants with “Paley”. I did not find
  the two-parameter entropy bounds or the finite comparisons stated above.
  The result uses published clique-cover and coloring theorems, with the
  improvement coming from applying them to the deficit with an explicit
  ground-set budget.
