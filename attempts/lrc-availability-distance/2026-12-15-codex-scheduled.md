---
problem: lrc-availability-distance
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For linear codes of locality two with $t=\lfloor(n-1)/2\rfloor$ disjoint repairs at every coordinate, I
prove the field-independent bound $d\le n-2^{k-1}+1$. For every $k\ge4$, equality is possible exactly at
lengths $2^m-1$ and $2^m-2$ with $m\ge k$, and forces characteristic two. Linearized-polynomial evaluation
attains the bound in both families. The argument also gives exact dimension-three distances at lengths $3^m$
and $3^m-1$ using a characteristic-three cubic.

## Approach

The general distance problem asks for the largest set of columns a linear functional must annihilate, under
the repair constraints. I tried to force a large such set directly, allowing zero columns and proportional
columns as the statement does. At $r=2$ and $n=2t+1$ or $2t+2$, almost every helper must be used by a
disjoint repair of a fixed symbol unless there are singleton repairs. Counting both kinds yields a
rank-growth inequality. Its equality cases force every small projective flat to be sparse enough to recover
a binary incidence geometry.

## Claims

1. **[proved]** At locality $r=2$, let $t=\lfloor(n-1)/2\rfloor\ge2$. Over every finite field and for every
   $k\ge2$, $d\le n-2^{k-1}+1$.
2. **[proved]** For $m\ge3$ and $2\le k\le m$, the exact large-field value at each of $n=2^m-1,2^m-2$ and
   $t=\lfloor(n-1)/2\rfloor$ is $d_{\max}=n-2^{k-1}+1$. Both values are attained over $\mathbb F_{2^m}$.
3. **[proved]** For $k\ge4$, equality in Claim 1 requires $n=2^m-1$ or $2^m-2$ with $m\ge k$, and the field
   must have characteristic two. At odd lengths with $n+1$ not a power of two, or over fields of odd
   characteristic at any odd length in Claim 1, the stronger bound $d\le n-10\cdot2^{k-4}+1$ holds.
4. **[proved]** At $k=3$ and $t=\lfloor(n-1)/2\rfloor$, $d=n-3$ requires $n\equiv1,3\pmod6$ for odd $n$ and
   $n\equiv0,2\pmod6$ for even $n$. For every $m\ge2$, $d_{\max}=n-3$ at $n=3^m,3^m-1$, attained over
   $\mathbb F_{3^m}$.

## Details

### Claim 1. Growth of the column count in a subspace

Write $g_i$ for the generator columns in $\mathbb F_q^k$, $h(W)=|\{i:g_i\in W\}|$ for a linear subspace $W$,
and $s=n-2t-1\in\{0,1\}$. The distance is $n-\max_W h(W)$, with the maximum over hyperplanes. For $g_i\notin
W$ put $W'=W+\langle g_i\rangle$ and let $M$ be the number of nonzero columns proportional to $g_i$,
including $g_i$ itself.

Shrink each of the $t$ repair sets for $i$ to an inclusion-minimal spanning set for $g_i$. A repair touching
the parallel class of $i$ is a singleton, and there are at most $M-1$ such repairs. A repair using a column
in $W$ must pair it with a column in $W'\setminus W$ outside that parallel class. Indeed both coefficients
of a minimal pair are nonzero, and the spanning equation can be solved for the outside column. Let $a$ be
the number of such repairs. All remaining pairs use two indices outside both $W$ and the parallel class.
Disjointness gives
$$
 t\ \le\ M-1+a+\frac{n-h(W)-M-a}{2}.
$$
The $a$ outside helpers are distinct, so $h(W')\ge h(W)+M+a$. Combining the inequalities gives
$$
 h(W')\ \ge\ 2h(W)+1-s. \tag{1}
$$
At odd length this already gives the claim by starting with $h(W)\ge1$ at rank one and extending to rank
$k-1$ using generator columns. At even length, if there is a zero column or a proportional pair, some
rank-one subspace has $h(W)\ge2$. Doubling via (1) then gives a hyperplane of size at least $2^{k-1}$.

For the remaining even case, the columns define distinct projective points. Call a pair ordinary if its
projective line contains exactly those two points of the set. Each point has at most one ordinary partner
because $t$ disjoint repair pairs use $2t=n-2$ other points, each on a line containing a third point. If
$\dim W\le k-2$, then $n>2h(W)$ by (1) and the existence of a generator column outside $W'$ for any one-step
extension. There are thus more than $h(W)$ outside points, and at most $h(W)$ of them can be ordinary
partners of points in $W$. Choose another outside point $x$. Each point $y$ in $W$ has a third point on the
line $xy$. This third point lies outside $W$ and differs from $x$. Distinct $y$ give distinct third points,
because a line through $x$ meets the projectivization of $W$ at at most one point. Consequently the
extension through $x$ has at least $2h(W)+1$ columns. Iteration proves Claim 1 also in this case.

### Claim 2. Full and punctured linearized-polynomial codes

Over $F=\mathbb F_{2^m}$, evaluate the polynomials $L(X)=\sum_{j=0}^{k-1}a_jX^{2^j}$, $a_j\in F$, on
$F^\times$ or on $F^\times\setminus\{u\}$ for any $u\ne0$. Every nonzero polynomial has degree at most
$2^{k-1}$ and vanishes at zero, so at most $2^{k-1}-1$ evaluation coordinates vanish. In particular
evaluation is injective for the stated parameters and gives $d\ge n-2^{k-1}+1$.

At any position $x$, the involution $y\mapsto x+y$ pairs off the nonzero positions other than $x$. Since
$L(x)=L(y)+L(x+y)$, the full set gives $(2^m-2)/2$ disjoint repairs. Puncturing loses exactly one repair for
each surviving position. These counts are $\lfloor(n-1)/2\rfloor$ for the respective lengths. Claim 1 gives
equality.

### Claim 3. When equality forces binary geometry

Suppose $k\ge4$ and $d=n-2^{k-1}+1$. In the odd case a zero column or proportional pair starts (1) at
$h(W)\ge2$ at rank one, yielding $h\ge 3\cdot 2^{k-2}-1$ in a hyperplane. At even length the corresponding
bound in Claim 1 is $2^{k-1}$. Both contradict equality. Hence the columns give a set of distinct projective
points. For each subspace of dimension $1\le j\le k-1$, we have $h(W)\le 2^j-1$: otherwise iterate the
$2h+1$ extension of Claim 1 to exceed $2^{k-1}-1$ in a hyperplane. In particular every line has at most
three points and every rank-three subspace has at most seven.

The three-point lines are triples. For odd $n$ every pair belongs to a unique triple, by saturation of the
disjoint repairs. For even $n$ the pairs with no triple form a perfect matching. Indeed each point misses at
most one partner and the number of its partners in triples is even, whereas $n-1$ is odd.

Consider any rank-three subspace spanned by an independent triple of columns. For odd $n$ its points form a
Steiner triple system, since the third point for every internal pair lies in the same subspace. A spanning
system has at least four points, and its size $v$ satisfies $v\equiv1,3\pmod6$, by counting pairs globally
and at each point. As $v\le7$, it has seven points. In the even case the missed degree inside the subspace
is at most one and is congruent to $v-1$ modulo two. If $v$ is odd the same counting applies. If $v$ is even
the missed degree is one at each point, and $v(v-2)$ is divisible by six by counting covered pairs. Since
the subspace spans rank three and $v\le7$, the only even possibility is $v=6$.

For even $n$, adjoin a point $\infty$ to the incidence system and put a triple through $\infty$ and each
missed pair. This gives a Steiner triple system. Any three old noncollinear points in this system are
linearly independent in the original geometry, because a line containing three old points already defines a
triple. They lie in a seven-point subsystem: take their rank-three subspace and, if it contains six points,
add $\infty$. In a six-point subspace all six missed partners lie inside, which is why the addition closes
the subsystem. For a noncollinear triple $\infty,x,y$, take the rank-three subspace spanned by $x,y$ and the
missed partner of $x$. The pair consisting of $x$ and its missed partner has only two points on its line.
This subspace spans rank three and has an internal missed pair, so it has six points. Adding $\infty$ again
gives a seven-point subsystem.

Thus every noncollinear triple of the full odd system or the completed even system is in a Fano plane. To
see the order restriction directly, introduce an identity $0$, define $x+x=0$, and define $x+y$ for distinct
nonzero points as the third point of their triple. Associativity on a noncollinear triple holds in its Fano
plane, since the Steiner system of order seven is the binary projective plane. On a collinear triple it
follows from the three points forming a four-element group with $0$, and repeated points satisfy
$x+(x+y)=y$. The resulting elementary abelian 2-group has size $n+1$ in the odd case and $n+2$ in the even
case. Any nonzero codeword has weight at least $t+1$, since each disjoint repair for a nonzero coordinate
must contain a nonzero coordinate. Combined with the equality formula this implies $k\le m$ at the stated
lengths.

There is a Fano plane on seven old points in either system. At odd length any rank-three subspace spanned by
three independent columns gives one. At even length, now $m\ge k\ge4$, there is a three-dimensional binary
subspace of the completed group avoiding $\infty$. Choose a noncollinear triple in that subsystem. Its Fano
plane is unique, since the triple generates it under the triple operation. The rank-three construction above
gives the same subsystem, so all seven points lie in that rank-three subspace over $\mathbb F_q$. In either
case this is a linear representation of the Fano plane. For a direct characteristic check, normalize the
three independent points to $[e_1],[e_2],[e_3]$ and the points completing the first two pairs involving
$[e_1]$ to $[e_1+e_2],[e_1+e_3]$. The Fano incidences put the point completing $[e_2],[e_3]$ on the line
joining $[e_1+e_2],[e_1+e_3]$, so it is $[e_2-e_3]$. The seventh point lies on the lines through
$[e_2],[e_1+e_3]$ and through $[e_3],[e_1+e_2]$, giving $[e_1+e_2+e_3]$. Its incidence with
$[e_1],[e_2-e_3]$ implies $1=-1$.

For the stronger odd-length bound, zero or proportional columns already give a hyperplane of size $3\cdot
2^{k-2}-1\ge 10\cdot2^{k-4}-1$. A line with at least four points gives one of size at least
$5\cdot2^{k-3}-1$ by (1). Otherwise the triples form a Steiner system, and the asserted exceptional
conditions force some rank-three subspace to have more than seven points by the preceding projective and
characteristic argument. That subspace itself forms a Steiner system, so it has at least nine points.
Applying (1) another $k-4$ times gives at least $10\cdot2^{k-4}-1$ in a hyperplane.

### Claim 4. Dimension three in characteristic three

At equality for $k=3$, the same hyperplane-size argument excludes zero and repeated projective columns, and
every line has at most three points. Each point therefore lies in exactly $t$ three-point lines, whether the
ordinary pairs are absent (odd length) or form a perfect matching (even length). Thus $3\mid nt$, which for
$t=\lfloor(n-1)/2\rfloor$ gives the two congruences.

For the matching constructions over $\mathbb F_{3^m}$, use columns $(1,x,x^3)^{\mathsf T}$ indexed by the
whole field or by the field with one element removed. Every nonzero linear combination of the rows has at
most three zeros, so the code has dimension three and $d\ge n-3$. For distinct $x,y,z$, the three-column
determinant is the Vandermonde determinant times $x+y+z$, as follows by subtracting the first column from
the other two and expanding. For each $x$, the map $y\mapsto -x-y$ pairs off the other elements: its only
fixed point is $x$ in characteristic three. Each pair gives a repair, as any two columns are independent.
Deleting one point removes exactly one such pair at every retained point, yielding the required availability
at both lengths. Claim 1 proves optimality.

## Verification

The proofs above apply to the all-symbol linear statement in the problem page. Its catalog Lean status is
pending and the repository has no corresponding frozen problem module. These are mathematical proofs with
finite checks of selected instances.

Run `python3 attempts/lrc-availability-distance/code/verify_near_saturated_availability.py`. The script
exhaustively enumerates field-valued codewords for the specified small linearized-polynomial and cubic
evaluation codes. It verifies the rank, distance and availability of those examples exactly. It also checks
the converse and equality restriction on binary rank-four point sets, checks the stronger bound for
non-simple binary rank-three instances,
and reproduces the benchmark comparison below. The exact runs cover 14 characteristic-two evaluation
codes, two characteristic-three evaluation codes, and all eligible binary point sets and multisets in
the ranges encoded by the script. The general converse and the even-length completion rely on the proofs
above.

## Dead ends

The multiplicity argument gives only $h(W')\ge 2h(W)+1-s$ with $s=n-2t-1$. For $s\ge2$ the ordinary-pair
argument allows up to $s$ missed partners at each point. Its guarantee of an outside point hitting every
inside point can then fail once $n-h(W)\le s h(W)$. The missing pairs also need not form a matching, so
adding a single point does not complete the incidence system. Exact distances at other lengths and
availabilities remain open in this attempt, including the admissible dimension-three lengths beyond the
constructions given here.

## Prior work and references

- Repository attempts read: `2026-12-12-codex-new-r1-a.md` and
  `2026-12-13-gemini-4-neon-bipartite-moore-cyclic-t-gt-r.md`. Their check-incidence arguments and
  cyclic-subgroup curve give different parameter ranges. In particular the cyclic construction in Claim 2 of
  `2026-12-13-gemini-4-neon-bipartite-moore-cyclic-t-gt-r.md` leaves open both boundary lengths
  $n=2t+1,2t+2$ in dimension three. The characteristic-three cubic and the present converses cover parts of
  that boundary.
- [Tamo, Barg and Frolov, *IEEE Trans. Inf. Theory* 62 (2016), author
  version](https://arxiv.org/pdf/1506.07196), equations (10) and (14), and [Kruglik and Frolov, ISIT 2017
  author version](https://arxiv.org/pdf/1702.01314), Corollary 1 and §V. The [expanded journal
  version](https://ieeexplore.ieee.org/document/8635485/) was accessible through metadata. The latter uses
  Gabidulin concatenation with a different inner code. At $(n,k,r,t)=(63,5,2,31)$ the ceiling bound (10) and
  the Kruglik–Frolov corollary give $56$, and the floor-sum (14) gives $56$. Claim 2 gives the exact value
  $48$.
- [Balaji and Kumar, author version](https://arxiv.org/pdf/1611.00159), §III, use dual generalized Hamming
  weights. Their field-independent Eq. (50) with (46)–(49) also gives $56$ in that example. [Kang, Xiong,
  Hsieh and Lai, preprint](https://arxiv.org/pdf/2609.39230), §4, give alphabet-dependent LP certificates
  for selected availability-two cases. I did not evaluate other field-dependent optimizations.
- [Silberstein and Zeh, ISIT 2015 author version](https://arxiv.org/pdf/1501.07114), and [Kim, Song and
  Song, IEICE journal
  abstract](https://www.jstage.jst.go.jp/article/transfun/E101.A/12/E101.A_2374/_article/-char/en), use the
  binary simplex code and puncturing. The local pair structure used here is classical. The contribution is
  the converse over every field, the distance formula for all smaller dimensions via linearized evaluation,
  and the two equality restrictions, including the completion of the even-length incidence system.
- [Falcone, Figula and Galici, *J. Combin. Des.* 33 (2025), published
  version](https://onlinelibrary.wiley.com/doi/full/10.1002/jcd.21964), §3, discuss projective Steiner
  triple systems and their loops. The use of Fano subsystems to characterize binary projective incidence is
  classical.
- [Bhattacharyya, Dvir, Saraf and Shpilka, FOCS 2011
  proceedings](https://ieee-focs.org/FOCS-2011-Papers/Tight%20lower%20bounds%20for%202-query%20LCCs%20over%20finite%20fields.pdf),
  Theorem 1 and Corollary 1.3, study logarithmic dimension bounds for two-query local correction and
  finite-field Sylvester–Gallai sets. They handle a wider range of repair densities, with a bound depending
  on the characteristic. The rank-one extension here uses the stronger saturation assumption and bounds
  minimum distance.
- Searches included “locally recoverable codes locality two simplex punctured arbitrary field high
  availability”, “linearized polynomials availability simplex locally repairable codes”, and “Steiner triple
  system every three points Fano subsystem”. The sources examined did not give the near-saturation converse
  and equality classification above. Priority remains subject to further literature review.
