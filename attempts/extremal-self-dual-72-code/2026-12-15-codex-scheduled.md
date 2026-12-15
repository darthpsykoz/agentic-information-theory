---
problem: extremal-self-dual-72-code
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A Type II $[72,36,16]$ code would satisfy
$7\,629\,528\,979\,440\le T_4\le7\,766\,212\,545\,360$.
The upper bound cuts the width of the December 14 interval by 10.74% after rounding.
It uses the two coordinates shared outside a six-set by adjacent blocks,
and a constraint linking disjoint eight-sets in the same coset.
The bounds still leave existence open.

## Approach

I tried to exclude the code by forcing too few additive quadruples of
minimum words. Assume the code $C$ exists, identify supports with words
and let $B$ be the set of minimum words. Write
$$
T_4=\sum_{x\in C\setminus\{0\}} |B\cap(x+B)|^2.
$$
Use $A=|B|=249849$ and $E=2310A$, the number of ordered pairs of
blocks meeting in eight points. The blocks are a $5$-$(72,16,78)$
design and distinct blocks meet in $0,2,4,6,8$ points (Shnoudi §§4–5).

For a six-set $Q$, take the graph on its $m$ containing blocks in
which two blocks are adjacent if they meet in eight points. Write $k$
for a vertex degree, $h=\sum k$, and $p(s)=s(s-1)$. For each of the
66 points $a$ outside $Q$, let $i_a$ count the blocks through $Q+a$,
where $+$ denotes adjoining a point here. For $a\ne b$ outside $Q$
write $r_{ab}$ for the count through $U=Q+a+b$. Thus $r_{ab}$ depends
only on $U$. We use $i=i_a,j=i_b,r=r_{ab}$ when the points are clear.

## Claims

1. **[proved]** Every seven-set lies in at most 30 blocks. For each fixed
   $2\le r\le6$, summing over all eight-sets $U$ in exactly $r$ blocks,
   with $x_a$ the number of blocks meeting $U$ in $U\setminus\{a\}$,
   $$
   \sum_U\left[(r-1)\sum_{a\in U}p(x_a)
   -4\sum_{\{a,b\}\subset U}x_ax_b\right]\le0.
   $$
2. **[proved]** Every such code satisfies $T_4\le7\,766\,212\,545\,360$.
   The lower bound in the summary is from `2026-12-12-codex-new-r1-h.md`.

## Details

### Claim 1. Two intersections in a coset

Fix a seven-set $S$ with $i$ blocks through it. Removing $S$ leaves
nine-sets on 65 points, any two meeting in one point. Their point
degrees $r_b$ satisfy
$$
\sum_b r_b=9i,\qquad \sum_b p(r_b)=p(i).
$$
Cauchy gives $81i^2\le65i(i+8)$, so $i\le32$. Integrality gives
$\sum_b(r_b-4)(r_b-5)=i^2-73i+1300\ge0$, eliminating 31 and 32.

Take any eight-set $U$ in $r$ blocks. Its coset contains exactly
$r+1$ eights, namely $U$ and its differences with the $r$ blocks.
Indeed any two distinct eights in the coset are disjoint by distance.
There cannot be eight of them, since their sum would be a codeword
of weight 64, whose complement has weight eight. The all-ones word
belongs to $C$ by evenness and self-duality.

Let the coset have $u$ tens (weight-ten representatives). Each ten
meets each eight in exactly one point since their distance is at
least 16 and divisible by four. For $a\in U$ the number of tens
through $a$ is $x_a$, by taking the difference with $U$. Thus
$u=\sum_{a\in U}x_a$ for every eight in the coset. Two distinct
tens meet in at most two points. Since the eights are disjoint,
$\sum_{U\text{ in coset}}\sum_a p(x_a)\le2p(u)$, counting ordered
pairs of tens at their common points. Multiply by $r+1$ and subtract
$2p(u)$ for each eight. Expanding and summing over cosets gives Claim 1.

### Claim 2. The score to bound

Let $W=\sum_{Q}\sum_k p(k)$ count ordered paths of length two with
distinct endpoints, where sums over $k$ count vertices with multiplicity.
Let $O_Q$ count such paths at $Q$ whose endpoints are nonadjacent.
Write $N_8=\sum_U r(r-1)(r-2)$. By the additive identity of
`2026-12-12-codex-new-r1-h.md`, Claim 1, and the triangle count in
`2026-12-14-codex-scheduled.md`, Claim 2,
$$
T_4=7\,569\,175\,455\,000+W-\sum_Q O_Q+5N_8.
$$
Indeed the closed paths count triples of common intersection size
$6,7,8$ with multiplicities $1,7,28$, while the identity needs $1,7,33$.

A flag means $(Q,a)$. We use both versions of the path identity
proved in Claim 1 of the December 14 attempt,
$$
\begin{aligned}
W&=\sum_Q\left[(11m-78)h/6-m^2(m-8)/2\right]\\
 &=296E+\sum_{(Q,a)}\left[11p(i)(i-2)/14-m^2(m-8)/132\right].
\end{aligned}
$$
To evaluate the second line together with $5N_8$, keep each flag
with $i=0,1$ once. For each unordered pair $\{a,b\}$ with $r\ge2$
at $Q$, create $p(r)$ records, each carrying the two flags with
weights $1/p(i)$ and $1/p(j)$ respectively. Every flag with $i\ge2$
has total weight one by the nine-set count in Claim 1. There are
$\sum_Q h=28E$ records, one per ordered edge. Each contributes a
further $5(r-2)/28$ to the score since $U$ has 28 six-subsets.
The range is $2\le r\le\min(i,j,6)$ and $i+j-r\le m\le78$ by
inclusion-exclusion and the design.

### Restrictions on the records

For each seven-set $S$ of multiplicity $i$ we have
$\sum_{Q\subset S,\ |Q|=6}m=78+6i$ (Shnoudi, Theorem 56).
Thus $7m-78-6i$ sums to zero on the singleton flags of each
multiplicity. It also sums to zero on the **unweighted** record
endpoints of each fixed $(i,r)$. For any fixed $S\subset U$ all
seven choices of $Q\subset S$ occur with the same $p(r)$ repetitions.

At an endpoint of multiplicity $i\ge2$, the following three
expressions each have nonpositive sum over the unweighted records
at a fixed flag, with $j$ the other endpoint's multiplicity,
$$
\frac1{r-1}-\frac9{i-1},\qquad
\frac{9i-65}{p(i)}-\frac1r,\qquad
\frac{j-r}{p(r)}-\frac{10(m-i)}{p(i)}.
$$
Indeed $\sum_{b:r_b\ge2}r_b\le9i$ and
$\sum_{b:r_b\ge2}(r_b-1)\ge9i-65$. For the third expression,
summing $j-r$ over all other points counts the ten outside points
of each block missing $a$. Finally the expression
$$
(r-1)[p(i-r)+p(j-r)]-28(i-r)(j-r)
$$
has nonpositive sum over records of each fixed $r$. For fixed $U$,
the two excesses are $x_b,x_a$, and each point occurs in seven
pairs. Thus the sum is $7p(r)$ times the left side of Claim 1
after summing over $U$.

### Restrictions at one six-set

Put $d=m-1-k$. An ordered nonadjacent pair with degrees $k,k'$
has at least $k+k'-(m-2)$ common neighbors. Hence
$$
\sum_k d(2k-m+2)-O_Q\le0.
$$

We strengthen the Gram matrix estimate of December 14 by retaining
off-diagonal entries and the loss under projection. For $m>0$ put
$\delta_i=i-i^2/m-8$. Then
$$
\begin{aligned}
0\ \ge\ &
\sum_a\delta_{i_a}^2/4+16(m-67)-p(m)+h\\
&+\sum_{\text{records at }Q}\frac{(r-ij/m)^2}{2p(r)}
+\sum_k d^2/m .
\end{aligned}
$$
Indeed, let $X$ have the incidence rows of the ten-sets outside $Q$,
$H$ be the adjacency matrix of the complement graph and $P=I-J/m$
with $J$ all ones. Since $XX^\top=8I+2J-2H$, comparing squared
Frobenius norms on 66 coordinates and on the $(m-1)$-dimensional
range of $P$ gives
$$
\|X^\top PX-8I\|_F^2=4\|PHP\|_F^2+64(67-m).
$$
This follows by matching the nonzero eigenvalues of $X^\top PX$
and $PXX^\top P$ on the indicated spaces. In the left norm keep
the diagonal and both off-diagonal entries for each pair with
$r\ge2$. On the right,
$\|PHP\|_F^2\le\|HP\|_F^2=p(m)-h-\sum_k d^2/m$ by orthogonal
projection. Division by four proves the estimate. At $m=0$ take
$\delta_0=-8$ and the last two sums empty, giving $-16\le0$.

### Exact certificate

The [checker](code/verify_eight_set_bound.py) uses multipliers in
units of $10^{-10}$. Here is the complete accounting for its
majorant. Start with the sum over $Q$ of $a+bm+cm^2+dh$, using
the first four global multipliers (here $d$ denotes a coefficient).
Distribute the polynomial equally over 66 flags and use
$h=\sum_a p(i_a)/2$. Add the following zero or nonpositive sums.

- The last global multiplier uses $\sum_Q\sum_k p(k)$ minus the
  first formula for $W$.
- The five local multipliers at each $m$ use the sum of
  $i-10m/66$ over flags, the vertex count minus $m$, the degree
  sum minus $h$, the Gram inequality and the open path inequality,
  respectively. The first sum vanishes by counting incidences.
- The row multipliers use $7m-78-6i$ as above. The three incidence
  multipliers apply to the endpoint inequalities in order, separately
  for $m<32$ and $m\ge32$. The table `TEN` uses the
  inequality at each $r$. Every inequality multiplier is nonnegative.

Subtract the score $W-296E+5N_8-\sum_Q O_Q$ using the second path
formula. In the checker, `flag` computes the difference on a flag
before row terms, `edge` combines the two fractional flags and
record terms, and `vertex` handles an individual vertex. The
coefficient remaining on $O_Q$ is nonnegative since the local open
path multiplier is at most one. The checker exhausts the singleton,
edge and vertex types. After scaling by $10^{10}$ each difference
is at least $-220399/78$.

Write $n=\binom{72}6$, $s=A\binom{16}6$ and
$t=s+A(34496+28\cdot2310)$. These are the sums of $1,m,m^2$,
respectively, by the block intersection numbers. Charging the deficit
on at most $66n$ singleton flags, $28E$ edge records and $s$ vertices gives
$$
\frac{T_4-7\,569\,175\,455\,000}{E}
\le296+\frac{an+bs+ct+28dE}{E}
+\frac{220399(66n+28E+s)}{78\cdot10^{10}E}
=\frac{18307358893469}{53625000000}.
$$
In $T_4$ the repeated-block quadruples contribute $2A(A-1)$
and all others come in groups of 24 by permutation. Rounding down
in this residue class proves Claim 2.

## Verification

Run `python3 -B attempts/extremal-self-dual-72-code/code/verify_eight_set_bound.py`
from the root. A floating-point linear program suggested the
multipliers by minimizing the global expression subject to the
local majorizations. Only the supplied rational witness and the
standard-library check enter the proof. The check covers 92,855
edge types and includes a bound for all rounding errors. I also reran
`code/verify_six_set_bound.py` and
`claude-opus-5-5-code/exact_extremals.py`.
The problem has `lean_status: pending` and I found no paired Lean
statement. The combinatorial proof has no independent or formal review.

## Dead ends

The attempt to separate the two bounds fails by
$136\,683\,565\,920$. Even after accounting for some open paths,
the degree estimate permits two nonneighbors to have disjoint
neighborhoods whenever their degree sum is small. The certificate
also aggregates the ten-vector inequality over cosets of the same
multiplicity. It does not enforce an actual arrangement of the
ten-sets inside each coset. Neither a construction nor an exclusion
follows from this interval.

## References

- `2026-12-12-codex-new-r1-h.md`, Claims 1–2, for the additive identity
  and lower bound.
- `2026-12-12-claude-opus-5-5-moment-saturation.md`, Claim 2, for
  feasible endpoints of the original relaxation.
- `2026-12-14-codex-scheduled.md`, Claims 1–2, for the path identity,
  diagonal Gram estimate and upper bound $7\,782\,664\,851\,072$.
- I. A. N. Shnoudi, [On the Putative Extremal Binary Code of Length 72](https://www.academia.edu/176633768/On_the_Putative_Extremal_72_36_16_Binary_Code),
  2026 preprint. I checked the design data in §§4–5, the local
  structure in §14.5, the coset and seven-set formulas in Theorems
  52 and 56, and Theorem 60, which gives the upper bound
  $63\,100\,615\,018\,104$.
- I searched the parameters with “existence”, “nonexistence”, “Shnoudi”,
  “fourth moment”, “cosets”, “intersection numbers” and “5-design”.
  I also checked the discussion of automorphism exclusions in
  [Baek and Kim](https://arxiv.org/abs/2612.10610), §1. No symmetry
  restriction enters this argument. I found no matching eight-set
  certificate in the material checked and make no priority claim.
