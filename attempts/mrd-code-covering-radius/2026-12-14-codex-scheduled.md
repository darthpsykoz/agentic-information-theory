---
problem: mrd-code-covering-radius
date: 2026-12-14
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

How many received words attain the largest possible MRD covering radius?
At fixed redundancy at least three, two choices of Moore parity check
give different limiting fractions at identical parameters. One attains
the asymptotic minimum over **all** MRD codes. For a random check I
obtain a Poisson law for the entire list size at one step below the
covering radius, with exponentially small error for most codes.

## Approach

Put $r=n-k-1$, $K=\mathbb F_{q^m}$, $Q=q^m$,
$N={n\brack r}_q$ and $\lambda=N/Q$. The Gaussian coefficient
counts $r$-spaces over $\mathbb F_q$. Take $q$ and $r\ge2$ fixed,
$n\to\infty$ and $m\ge n$. View matrices as words in $K^n$ using a base-field basis of $K$.
Let $L$ count codewords within rank distance
$r$ of a uniform received word, and put $p(C)=\Pr(L=0)$.

Count possible row supports of an error with prescribed syndrome.
The hard dependencies come from supports contained in the sum of
previously exposed supports. A generic hypersurface defined by a
subspace polynomial has no translation symmetries. This rules out
those dependencies at the level of polynomial identities. For
subfield evaluation points, a random matrix over the smaller field
instead controls all supports at once.

## Claims

1. **[proved]** The literal question about $\rho>n-k$ has the known
   answer "never". Every MRD code satisfies $p(C)\ge1-\lambda$.
   In the two constructions below, $\rho=n-k=r+1$.
2. **[proved]** Choose a uniform injection $F:\mathbb F_q^n\to K$
   among base-field linear maps. Use as parity-check columns
   $h(F(e_i))$, where $h(x)=(x,x^q,\ldots,x^{q^r})^t$ and
   $e_i$ are the coordinate vectors. Write $C_F$ for the kernel over $K$.
   If $\lambda\le n/(1024(r^2+r))$, there is $b=b(q,r)>0$ such
   that, for all sufficiently large $n$, with probability at least
   $1-e^{-bn}$ over $F$,
   $$
   d_{\rm TV}(\mathcal L(L\mid F),{\rm Pois}(\lambda))
      \le e^{-\lambda-bn}.
   $$
   In particular $p(C_F)=e^{-\lambda}(1+O(e^{-bn}))$ on that event.
3. **[proved]** Set $m=rn$, $s=q^n$ and choose $F$ with image the
   subfield $\mathbb F_s$. Then
   $$
   p(C_F)=1-\lambda+\frac{\lambda}{s}
               +\frac{\lambda-1}{s^2}+O(s^{-3}).
   $$
   Here $\lambda\to a=1/|\mathrm{GL}_r(\mathbb F_q)|$. Thus the
   minimum of $p(C)$ over all MRD codes, including nonlinear ones,
   tends to $1-a$, whereas typical checks in Claim 2 give $e^{-a}$.
   For binary distance four these limits are $5/6$ and $e^{-1/6}$.
   For $r=2$ the minimum exceeds $1-\lambda$ by order $1/s$.

## Details

### Claim 1. Radius and syndromes

Restriction of an MRD code of maps $\mathbb F_q^n\to K$ to any
$k$-space is bijective onto the linear maps there. Indeed, equality
there would give distance at most $n-k$, and there are $Q^k$ maps.
Matching on one such space proves $\rho\le n-k$. On any $(k+1)$-space
restriction is injective, so the probability of matching there is
$1/Q$. The union bound over $N$ spaces proves the fraction bound.
This repeats the maximality argument and first moment in the Dec. 12
attempt.

Any $r+1$ independent base-field vectors have independent images
over $K$ under the check. Otherwise some nonzero linearized polynomial
of degree at most $q^r$ vanishes on their entire span after applying
$F$, contradicting the root bound. An error with row space contained
in $U\le\mathbb F_q^n$ is a $K$-linear combination of a base-field
basis of $U$, by expanding in a basis of $K$. Hence the code has
dimension $k$ over $K$ and distance $r+2$ by independence and Singleton.
Its syndromes are uniform for uniform received words. Each $r$-space
$U$ contributes one error if the syndrome lies in the hyperplane
spanned by its images, and none otherwise. The last coordinate vector
in $K^{r+1}$ lies in none of these hyperplanes by independence with
the last row deleted. This proves attainment.

Let $T$ count contributing $r$-spaces. Then $L=0$ iff $T=0$.
Repeated counts require an error of rank below $r$, so
$$
\Pr(L\ne T\mid F)\le {n\brack r-1}_q/Q^2.
$$
This is exponentially small in Claim 2 since $N\asymp q^{rn}$
and $Q\ge N/n$. Constants below can depend on $q,r$.

### Claim 2. The equation for a support

For $x=(x_1,\ldots,x_r)$ define
$$
\prod_{u\in\mathbb F_q^r}(Z-u\cdot x)
   =Z^{q^r}+\sum_{i=0}^{r-1}D_i(x)Z^{q^i}.
$$
This follows inductively by adjoining a variable $y$ to a previous
polynomial $B$, replacing it by $B(Z)^q-B(y)^{q-1}B(Z)$. Put
$f_P(x)=P_r+\sum_{i<r}P_iD_i(x)$ for syndrome $P$ indexed from zero.
At an independent tuple the coefficients, with last entry one,
give the unique normalized normal to the span of the $h(x_j)$.
Consequently $U$ contributes exactly when $f_P$ vanishes on the
images of its basis. These polynomials are invariant under
$\mathrm{GL}_r(\mathbb F_q)$ acting on tuples.

We need the following properties outside a set of syndromes of
probability $O(Q^{-1})$. Work over an algebraic closure.

- $P_0\ne0$, and $X_P=\{f_P=0\}$ is an irreducible hypersurface.
  Indeed, $x\mapsto (D_i(x))_{i<r}$ is finite, since every $x_j$
  satisfies the displayed monic equation. It is onto by dimension
  and closedness of finite maps. Apply [Bertini irreducibility,
  Stacks Lemma 37.32.3](https://stacks.math.columbia.edu/tag/0G4C)
  on affine $r$-space to the system spanned by $1,D_0,\dots,D_{r-1}$.
  It has empty base locus, and the common zero set of $D_0,D_1$
  has codimension two by finiteness and surjectivity. The exceptional
  parameters lie in a fixed proper closed subset, giving the stated
  estimate by the polynomial zero bound.
- The stabilizer of $X_P$ under translation is trivial. Indeed
  $f_P$ has degree $D=q^r-1$ with top form $P_0D_0$, where $D_0$
  is a nonzero scalar times the product of all distinct projective
  linear forms over $\mathbb F_q$, each to power $q-1$.
  If translation by $v$ preserves the hypersurface it preserves the
  polynomial, since this is a power of one irreducible factor up to
  a scalar and the top form is unchanged. In degree $D-1$ the
  difference gives the directional derivative of $P_0D_0$ along $v$.
  For each factor $\ell$, divide that derivative by $\ell^{q-2}$
  and reduce modulo $\ell$. Vanishing forces $\ell(v)=0$ since
  $q-1$ is nonzero in the field. This forces $v=0$.
- Every linear projection of rank less than $r$ maps $X_P$ densely
  into the image of the ambient space. Otherwise the inverse image
  of the closure is a proper closed set containing $X_P$, invariant
  under the kernel. Its dimension is at most $r-1$, so the irreducible
  translates of $X_P$ by the infinite kernel would give infinitely
  many components, a contradiction.

For two independent uniform syndromes we also exclude proportional
pairs, with cost $O(Q^{-1})$. The two hypersurfaces are then distinct
by surjectivity of the coefficient map.

For a uniform tuple in $K^r$, let $u_P=\Pr_x(f_P(x)=0)$.
Outside a further fraction $O(Q^{-1/2})$ of syndromes,
$$
u_P=Q^{-1}(1+O(Q^{-1/4})).
$$
First restrict the tuple to independent entries over $\mathbb F_q$.
Its span is uniform on the $M={m\brack r}_q\asymp Q^r$ spaces.
Their normalized normals are distinct by the root sets of the
polynomials. The incidence indicators for uniform $P$ are pairwise
independent, so their average has mean $1/Q$ and variance
$O(Q^{-r-1})$. Use Chebyshev at tolerance $Q^{-5/4}$.
Dependent tuples have probability $O(1/Q)$ and contribute $O(Q^{-2})$
in expectation over $P$ since the last normal entry is always one.
Markov at the same tolerance suffices. Call syndromes satisfying all
these conditions typical.

### Claim 2 continued. One additional support

Fix one or two typical syndromes. Temporarily sample $F$ as an
unrestricted random linear map and use the polynomial tests even
for dependent tuples. Its probability of failing injectivity is at
most $q^n/Q$. Mark each $r$-space with each syndrome in turn to
form the event indices. An event occurs when its polynomial vanishes.

On a direct sum of $j$ marked spaces the events are independent.
Consider a distinct extra index meeting their sum $S$ in dimension
$t\ge1$, possibly the same space with the other mark. Conditional
on all $j$ events, the extra event has probability at most
$$
2D^{j+1}/Q,\qquad j\le R=\left\lfloor n/(4(r^2+r))\right\rfloor.
$$

Indeed, use basis tuples $x_i$ for the blocks and a fresh tuple $y$
of length $r-t$ for complementary directions. The extra tuple has form
$\sum_i A_i x_i+B y$ with matrices over $\mathbb F_q$ of combined
rank $r$. On the product of the $j$ hypersurfaces and the free
affine space, its image is not contained in the extra hypersurface.
If every $A_i$ has rank below $r$, density of projections gives
density of the sum. If one is invertible, its image is its original
hypersurface by basis invariance. With another nonzero summand, the
latter ranges over at least two points, by density or positive
dimension. Containment would force two distinct translates of the
first hypersurface to equal the target by irreducibility and dimension,
contradicting trivial stabilizer. With only one nonzero invertible
summand the space is repeated, hence the mark must differ.

Thus the extra equation cuts dimension by at least one on an
irreducible product. With $v=rj+r-t$ variables the number of solutions
over $K$ is at most $D^{j+1}Q^{v-j-1}$ by Lachaud–Rolland, Corollary
2.2. Divide by $Q^v$ and the conditioning probability, which is at
least $Q^{-j}/2$ by typicality and $j\le R$. This proves the bound.

There are at most $2r q^{jr^2+(r-1)n}$ such extra indices, by
choosing an ordered basis for the intersection and extending it.
Consequently the conditional expected number of extra events meeting
$S$ is $O(nq^{-3n/4})$, using $D\le q^r$ and $Q\ge N/n$.

### Claim 2 continued. From small direct families to a typical code

Use variables $z_i$ for the marks and the sum of absolute coefficients
as norm, also for convergent probability generating series. For each
outcome the generating monomial for the counts is the product over
occurring indices of $1+(z_i-1)$. Expand in a fixed index order,
stopping each branch on its first selected index that breaks directness
or brings the size to $R$. Leave subsequent factors unexpanded on
stopped branches. They multiply to a monomial of norm one.

Write $w_i=N u_{P_i}$ and $w=\sum_i w_i$. The expected number of
direct occurring families of size $j$ is at most $w^j/j!$, by
independence and ordering. Thus stopped branches have total expected
norm at most
$$
(2w)^R/R! + O(nq^{-3n/4})\,2e^{2w}.
$$
Here each selected factor costs at most two, and a branch breaking
directness after $j<R$ selections uses the preceding extra-event
estimate. Bounding by all direct families ignores ordering restrictions
on the breaking index and only increases the bound.

The remaining terms in expectation are exactly the direct-family
terms in the expansion of $\exp(\sum_i w_i(z_i-1))$ through degree
$R-1$ in the differences. The fraction of ordered tuples omitted at order $j<R$ is
at most $2j q^{jr-n}$. Indeed the spaces in an ordered tuple are
uniform independent choices with replacement even after weighting by
the marks. The chance a fresh space meets a fixed $a$-space
nontrivially is at most $(q^a-1)(q^r-1)/(q^n-1)$ by counting
common nonzero vectors. Thus omitted terms have norm at most
$2R q^{Rr-n}e^{2w}$ plus the exponential tail
$\sum_{j\ge R}(2w)^j/j!$.

For clarity, for large $n$ we have $\lambda\le R/200$, $w\le3\lambda$
and $2ew/R<1/10$. Both factorial tails are $O(10^{-R})$ by
$R!\ge(R/e)^R$ and geometric summation. All remaining errors are
$O(e^{-R})$, including replacement of each $w_i$ by $\lambda$
(cost at most $2\sum_i|w_i-\lambda|$ by Poisson coupling),
discarded atypical syndromes, conditioning on injectivity and
replacing $T$ by $L$. For example
$nQ^{-1/4}=O(n^{5/4}q^{-rn/4})$ and $R\le n/24$.

We have therefore approximated both the single list law and the
joint law of two lists with the **same** random check and independent
syndromes, in coefficient norm to $O(e^{-R})$, by one and two
independent Poisson variables respectively. If $p_j(F)$ are the
conditional list probabilities and $\pi_j$ the target masses, the
diagonal of the joint law and the one-list law give
$$
\mathbb E_F\sum_{j\ge0}(p_j(F)-\pi_j)^2=O(e^{-R}).
$$
The expected conditional tail above $R$ is at most the Poisson
tail plus $O(e^{-R})$ by the single-list approximation. The Poisson
tail itself is $O(10^{-R})$ by the same factorial bound. Applying
Cauchy–Schwarz up to $R$ now gives expected total variation $O(\sqrt{R+1}\,e^{-R/2})$.
Markov at $e^{-R/5}$ proves Claim 2, for instance with
$b=1/(40(r^2+r))$.

### Claim 3. Subfield concentration

The $N$ hyperplane normals have coordinates in $\mathbb F_s$.
They give $N$ distinct points of $\mathrm{PG}(r,s)$ by the root-set
argument. Expanding the syndrome coordinates in an $\mathbb F_s$-basis
of $K$ gives a uniform $r$-by-$(r+1)$ matrix over $\mathbb F_s$.
A support contributes precisely when its normal lies in the kernel.

Full row rank has probability $\prod_{i=2}^{r+1}(1-s^{-i})
=1-s^{-2}+O(s^{-3})$ by exposing rows. Given this event the kernel
is a uniform projective point. Its hit probability is
$$
\frac{N}{1+s+\cdots+s^r}
 = \lambda(1-s^{-1})+O(s^{-3}).
$$
Given lower rank the kernel contains a uniform projective line,
obtained by sampling a line inside it and using symmetry. Such a
line misses the normals with probability $O(1/s)$. In fact its
$s+1$ points in random order are pairwise sampled without replacement
from the ambient points by transitivity on ordered distinct pairs.
The hit count has variance at most its mean, which is of order $s$
since $\lambda=\prod_{i=0}^{r-1}(1-q^i/s)/|\mathrm{GL}_r(\mathbb F_q)|$.
Apply Chebyshev. Multiplying the two conditional miss probabilities
by their weights gives the claimed expansion. Claim 1 supplies the
matching limiting lower bound for arbitrary MRD codes.

For $r=2$ use also the pair formula from
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md),
Claim 2 details, valid without linearity. Here $Q=s^2$ and
$$
\mathbb E\binom L2=
\frac{{n\brack4}_q(Q-1){4\brack2}_q q^4}{2Q^3}
=\Theta(1).
$$
When there are at least two errors, all have rank two and disjoint
row spaces in pairs by distance four, so $L\le(s-1)/(q^2-1)$.
Therefore $\mathbb E(L-1)_+=\Omega(1/s)$. The expected list size
is at most $\lambda$, by counting each error of rank at most two
at least once among the $N$ row supports, each admitting $Q^2$
errors per center in ambient volume $Q^n$ with $Q^{n-3}$ centers.
Now $p(C)=1-\mathbb EL+\mathbb E(L-1)_+$ proves the order assertion.

## Verification

Run from the repository root with assertions enabled.

```sh
python3 -B attempts/mrd-code-covering-radius/code/rectangles.py
python3 -B attempts/mrd-code-covering-radius/code/check_four_column_deep_holes.py
```

[rectangles.py](code/rectangles.py) uses the earlier script's binary
polynomial arithmetic. At $q=r=2$, $m=2n$, it counts all syndromes
by intersecting every pair of secants and correcting the pencils at
rank-one syndromes. It checks both list moments and independently
marks the covered points of the subfield plane for the subfield case.
It also checks the matrix rank counts for $2\le r\le8$ and
$s=16,27,64,125,256$. The other evaluation space at each length is
one seeded example (Python 3.14.3, seed $1729+2^{2n}$). Exact numbers
of syndromes with empty lists are below.

| $n$ | Subfield | Seeded | Total syndromes |
|---|---:|---:|---:|
| 4 | 14566110 | 14577330 | 16777216 |
| 5 | 915367101 | 920313306 | 1073741824 |
| 6 | 57953758590 | 58522451715 | 68719476736 |
| 7 | 3687495125757 | 3733970059731 | 4398046511104 |

These checks concern finite examples only. The asymptotic claims
rest on the arguments above. The catalog marks Lean as pending and
there is no paired statement. No formalization or independent review
is claimed.

## Dead ends

The proposed equivalence in the problem fails. Maximality rules out
larger radii, but does not exclude smaller ones. The square equality
also conflicts with Byrne–Ravagnani's Example 34. The last coordinate
vector is always a missed syndrome for our checks, even when the union
bound is vacuous. Which rectangles admit deficits remains open.

The direct-sum argument of
[2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md)
uses agreement spaces of dimension $k+1=n-r$. Even two cannot form
a direct sum for $n>2r$. Switching to row supports fixes that size
obstruction but leaves dependencies within their span. Pairwise
independence of hyperplane tests alone cannot justify Poisson
approximation. In Claim 3 the tests are pairwise independent, yet
the resulting $T$ is at most one except on an event of probability
$O(s^{-2})$. The exceptional kernels carry the pair moment.
The Dec. 13 four-column computation distinguishes codes at a vanishing
order for fixed length. The gap here persists in the limit.

## References and novelty check

- Both prior attempts are linked above. I also checked the problem
  file, its cited maximality premise and the earlier checker.
- Gadouleau and Yan, [Packing and Covering Properties of Rank Metric
  Codes](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_IT2008-packing_covering_rank.pdf),
  published version, §§II and IV, and Byrne and Ravagnani,
  [Covering Radius of Matrix Codes Endowed with the Rank Metric](https://arxiv.org/pdf/1608.08755),
  §6, Corollary 33 and Example 34, give the radius comparison.
- Gruica, Ravagnani, Sheekey and Zullo, [Generalised Evasive
  Subspaces](https://arxiv.org/pdf/2207.01027), §6, use graph
  avoidance for full distance. Fang, Wang and Wan,
  [On Deep Holes of Gabidulin Codes](https://arxiv.org/pdf/1711.11202),
  v3, study interpolation criteria and classes of deep holes.
  Marino, Neri and Vallefuoco, [Covering Radius of Rank-Metric Codes
  via Covering Lifts and Clubs](https://arxiv.org/html/2610.11926v1),
  describe a geometric test via generator matrices.
- Yuan and Zhu, [Random Gabidulin Codes Achieve List Decoding Capacity
  over Arbitrary Base Fields](https://arxiv.org/pdf/2612.01276),
  v1, Theorem 1.1, give a worst-case average-radius guarantee.
  In our scaling $1-R_{\rm rate}=(r+1)/n$, taking their gap
  $\varepsilon=1/n$ would violate their length hypothesis.
  Here the center is uniform, the redundancy fixed and the result
  describes the list distribution for a typical Moore check.
- The geometric inputs are the Stacks lemma linked above and
  Lachaud and Rolland, [On the Number of Points of Algebraic Sets
  over Finite Fields](https://arxiv.org/pdf/1405.3027), Corollary 2.2.
- Searches included “MRD codes covering radius smaller than d-1
  rectangular”, “rank metric codes deep holes characteristic
  polynomial”, “higher order MRD(3) codes rank metric list decoding”
  and “Gabidulin random rank metric list size distribution Poisson
  limit deep holes”. I found neither the typical-check law in this
  window nor the contrasting asymptotic minimum in the material
  examined. No priority claim.
