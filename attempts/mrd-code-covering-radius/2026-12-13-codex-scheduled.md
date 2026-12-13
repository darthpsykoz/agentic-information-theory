---
problem: mrd-code-covering-radius
date: 2026-12-13
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

Every rectangular MRD code with at most four columns has covering radius
`n-k`, including nonlinear binary five-by-four codes, for which the sphere
covering bound alone does not settle the radius. The uncovered fraction
improves the bound from using overlaps with a single center. For binary
four-column full-distance MRD codes, I obtain the exact maximum fraction of
rank-three deep holes over all codes for every extension degree at least
seven. An exact formula for the extension-field-linear subclass explains why two Gabidulin
codes of the same parameters can have different deep-hole counts.

## Approach

Restriction to any `k`-dimensional domain returns the known universal upper
bound. To study the remaining possibility of smaller radii, count overlapping
balls at half the even minimum distance. In the four-column binary case, an
extension-field-linear code gives 35 projective lines in its syndrome space.
The concurrence multiplicities are determined by products of elements of the
evaluation space.

## Claims

1. **[proved]** No MRD code in the problem has radius larger than `n-k`,
   and this radius is always attainable. For `m>n` and `2≤n≤4`, the
   radius spectrum is the singleton `{n-k}` for every `q,k`.
2. **[proved]** Let `C` be any binary `m×4` MRD code of minimum distance
   four. Put `Q=2^m`, and let `p(C)` be the fraction of ambient matrices
   at distance three from the code. Then
   $$
   1-35/Q+202/Q^2-168/Q^3
   \;\le p(C)\le\;
   1-35/Q+370/Q^2-336/Q^3.
   $$
   For `m=5` the lower bound is `403/4096`. The upper bound is attained
   for every `m≥7`.
3. **[proved]** For a binary four-column full-distance code linear over
   `K=F_{2^m}`, let `E⊂K` be the binary span of the four independent
   coordinates of a generator. Let `h(E)` count the quadratic forms in
   the kernel of multiplication `Sym²(E)→K` that can be written
   `ad+bc` for a binary basis `(a,b,c,d)` of `E`. Products in this
   expression are formal symmetric products. Let `e(E)=1` when
   `F_4⊂K` and `E` is an `F_4`-subspace, and let `e(E)=0`
   otherwise. Then
   $$
   p(C)=\frac{Q-1}{Q^3}\left(Q^2+Q+1-35(Q+1)+370-2h(E)+4e(E)\right).
   $$
   For any element `α` of degree `m≥9` over `F_2`, the evaluation
   spaces with bases `(1,α,α²,α⁴)` and `(1,α,α²,α³)` give,
   respectively, `h=0` and `h=4`, with `e=0` in both cases.
   Their deep-hole fractions differ by `8(Q-1)/Q³`. The same two
   values occur at `m=7,8` with the explicit choices below.

## Details

### Claim 1 and the finite rectangular radius

Write `V=F_q^n` and `W=F_q^m`. Two codewords coinciding on a
`k`-space have difference of rank at most `n-k`. Thus restriction
to any `k`-space is injective and hence bijective by cardinality.
Any ambient map agrees with some codeword on that space, giving the upper
bound. For attainment, embed `V` in `F_{q^m}` and take the
evaluations of `Σ_{i<k} a_i x^{q^i}`. The ordinary polynomial root
bound gives minimum distance at least `n-k+1` and distance at least
`n-k` from the evaluation of `x^{q^k}`. Injectivity of the evaluation
and the Singleton bound give the required MRD size and distance.

For minimum distance two the code is proper and its radius is one. For
minimum distance three, a uniform ambient map has probability `Q^{-1}`
of agreeing with a codeword on any given `(n-1)`-space, where
`Q=q^m`. This follows from injectivity of restriction and the MRD
cardinality. There are `(q^n-1)/(q-1)<Q` such spaces, so the union
bound leaves an ambient map at distance two.

For distance four and `n=4`, agreement on a 2-space likewise has
probability `Q^{-1}`. The number of planes is
`(q²+1)(q²+q+1)`, which is less than `q⁵` for `q≥3` and is 35
for `q=2`. With `m>4`, this settles every case except `q=2,m=5`.
Claim 2 gives a strictly positive fraction there.

### Claim 2 and overlap at half the minimum distance

The following calculation applies to any even minimum distance
`d=2r` and an MRD code in `F_q^{m×n}`. Write `M=q^{mk}` for its
size, `Q=q^m`, and `[a b]_q` for the number of `b`-spaces in
`F_q^a`. If `L(A)` counts codewords at distance at most `r`
from a uniform ambient matrix `A`, then
$$
\begin{aligned}
\mathbb E L &= \frac{M}{Q^n}\sum_{i=0}^r [n\ i]_q\prod_{j=0}^{i-1}(Q-q^j),\\
\mathbb E\binom L2 &= \frac{M}{2Q^n}[n\ 2r]_q(Q-1)[2r\ r]_q q^{r^2}.
\end{aligned}
$$
The ball volume counts kernels and injective maps on the quotient.
To count pairs of centers, fix one center. Its distance-`2r`
neighbors have kernels of difference of dimension `k-1=n-2r`.
On each such space exactly `Q` codewords agree with the fixed center,
by extending the space to a `k`-space. Each other codeword that
agrees has exactly that kernel by minimum distance.

A pair of balls intersects only at center distance `2r`. Let
`D=B'-B` be the difference of those centers. If `A` is in both
balls, `A-B` and `B'-A` have rank `r` and their images are
complementary in the image of `D`. Each ordered decomposition of
that image into two `r`-spaces gives a unique solution by projecting
`D` onto each summand. There are `[2r r]_q q^{r²}` such
decompositions. This is the half-distance case of the ball
intersection count in Gadouleau–Yan, Proposition 5.

When `L≥2`, every error has rank `r`. Their row spaces are
pairwise disjoint except at zero because every pair of errors has
difference of rank `2r`. Hence `L≤s=floor((q^n-1)/(q^r-1))`.
The pointwise bound for the number of extra covers is
$$
\frac{2}{s}\binom L2\le (L-1)_+\le\binom L2.
$$
Since `Pr(L=0)=1-E L+E (L-1)_+`, these give two bounds using the
displayed moments. For `n=4,q=2,r=2` they give Claim 2 with
`s=5`, ball volume `35Q²-90Q+56` and pair intersection 560.
Equality in the upper bound holds exactly when `L≤2` at every
matrix. Claim 3 constructs such codes and proves attainment.

### Claim 3 and the projective incidence formula

By using the four generator coordinates as a binary basis of `E`,
ambient words are maps `A:E→K` linear over `F_2`. The codewords
are scalar multiplications. Work in the three-dimensional
`K`-vector quotient of these maps modulo the code. For each plane
`U⊂E`, the constraint that `A|_U` be a scalar multiplication
is one nonzero linear condition, so it gives a line in `PG(2,K)`.
The 35 lines are distinct. Given two different planes, first
specify a scalar multiplication on one plane, then choose the
value on a vector of the second plane outside the first so that
the second restriction fails. The quotient origin is covered, and
every projective point gives `Q-1` nonzero quotient vectors.
Thus if `j_P` is the number of lines through `P`, inclusion by
multiplicity gives the projective complement size as
$$
Q^2+Q+1-35(Q+1)+\sum_{P:j_P\ge2}(j_P-1).
$$

If two good planes intersect, their multipliers coincide. The map is
multiplication on their 3-dimensional sum and therefore on the seven
planes it contains. No other plane is good since it would intersect
the sum and force global multiplication. Each of the 15
3-dimensional subspaces gives one such projective point. These
points account for `15·21` of the `binom(35,2)=595` pairs of
lines. The other 280 line pairs correspond to disjoint good planes.

For a point with disjoint good planes `U,V`, write the two
multipliers as `s,t` respectively. They are distinct since the
quotient point is nonzero and `U⊕V=E`. A third good plane must
be disjoint from both and so is the graph of a binary isomorphism
`f:U→V`. Its multiplier `w` must satisfy
`(s-w)u=(w-t)f(u)` for all `u∈U`. Equivalently `f(u)=cu`
for a scalar `c∈K^*` with `cU=V`. Each such scalar gives the
plane and its multiplier `(s+ct)/(1+c)`. The denominator cannot
vanish because `U≠V`. If any such scalar exists, the number of
choices is the size of the scalar stabilizer of `U`. The scalars
taking `U` into itself form a subfield of `K`, since they form
a finite subring containing one, and `U` has dimension two over
`F_2`. The stabilizer therefore has size one or three. The only
off-system multiplicities of at least two are two, three and five.

A point of multiplicity five can occur only when `U,V` are
`F_4`-lines and `E` is an `F_4`-space. Conversely, for such
`E` any two distinct `F_4`-lines give the point at which all
five are good. Uniqueness follows because two lines of the projective
arrangement share exactly one point. Thus the number `N_5` of
multiplicity-five points is `e(E)`.

It remains to count triples of pairwise disjoint good planes.
Write any three pairwise disjoint binary planes as
`⟨a,b⟩, ⟨c,d⟩, ⟨a+c,b+d⟩` with a basis `(a,b,c,d)`.
The graph criterion says they concur exactly when `ad+bc=0`
as a field element. The corresponding formal quadratic form
`ad+bc` is invariant under changing the matched bases of the
first two planes, since the change-of-basis determinant is one.
It is invariant under swapping the first two planes and under
replacing the second by the third, as is seen by expanding the
formal products. Therefore an unordered triple determines a
unique hyperbolic quadratic form on the binary dual of `E`.

Each hyperbolic form belongs to exactly two triples. Indeed, there
are `35·16·6/6=560` triples, by choosing an ordered complementary
pair of planes and then a graph isomorphism, and dividing by the six
orders. There are 280 hyperbolic forms. To count them, an alternating
polar form in dimension four has six entries above the diagonal.
Its Pfaffian is the dot product of the three entries in one set of
opposite pairs with the three in the other set. There are `7·4=28`
ways to get Pfaffian one. For each such polar form, choose symplectic
coordinates so one refinement is the hyperbolic form `Q_0`.
All refinements are `Q_0(x)+B(u,x)=Q_0(x+u)+Q_0(u)` for a
unique `u`. Exactly ten choices have `Q_0(u)=0`, giving ten
zeros for the refinement instead of six. The ten are translates
with the constant removed by the polar identity, and are
hyperbolic: equivalently each has the same number of zeros as
`Q_0`, which determines the type of a nonsingular binary
quadratic form. For a direct way to see this last criterion,
decompose into two orthogonal nonsingular planes by a symplectic
basis. Each plane is hyperbolic or anisotropic, with respectively
three or one zeros. Ten zeros in dimension four occurs for two
hyperbolic or two anisotropic planes. Two anisotropic planes
contain a totally singular 2-space by taking the graph of an
isometry between them, and any nonsingular 4-space with a totally
singular 2-space has a hyperbolic basis. For the latter, choose
a basis of the singular plane and dual partners under the polar
form, adjust the partners by the corresponding singular vectors
to make their quadratic values zero, and add one singular vector
to the opposite partner if necessary to make the partners
orthogonal. Finally, the change-of-basis group is transitive on
forms of the shape `ad+bc` and the triple-to-form map commutes
with it, so the fiber size is `560/280=2`.

Writing `N_3` for the number of off-system points of multiplicity
three, we get `N_3+10N_5=2h(E)`. The excess incidence
`Σ(j_P-1)` is
`15·6+280-N_3-6N_5=370-2h(E)+4e(E)`, proving the formula.

For the two explicit evaluations, products have polynomial degree
at most eight, so evaluation at `α` of degree at least nine
introduces no additional relation. With basis degrees
`0,1,2,4`, the kernel of multiplication is spanned by
`x₀x₂+x₁²` and `x₀x₃+x₂²`, where `x_i` are the
formal basis vectors. Every nonzero combination has polar rank
two, so `h=0`. In particular there can be no multiplicity-five
point. For degrees `0,1,2,3`, the kernel is spanned by
`P=x₀x₂+x₁²`, `R=x₀x₃+x₁x₂` and `S=x₁x₃+x₂²`.
The polar Pfaffian of `aP+bR+cS` is `ac+b`. The four
nonsingular forms `R,P+R,R+S,P+S` are hyperbolic, as is seen
for the last three by the respective decompositions
`x₀(x₂+x₃)+x₁(x₁+x₂)`,
`x₃(x₀+x₁)+x₂(x₁+x₂)`, and
`x₂(x₀+x₂)+x₁(x₁+x₃)`, each on four independent factors.
Also, the evaluation space has no `F_4`-line. Otherwise it
contains independent elements represented by polynomials `F,G`
of degree at most three whose ratio has order three.
Then `F²+FG+G²=0` as a polynomial, since its degree is at most six.
After canceling a gcd, the identity implies `G` divides `F²`,
so `G` is constant, and comparison of degrees makes `F`
constant as well. This contradicts independence. Substitution
in the formula gives the two asserted fractions.

For `m=7` and `m=8` choose roots of
`X⁷+X+1` and `X⁸+X⁷+X²+X+1`, respectively. To check
irreducibility, the remainders of the first polynomial modulo
`X, X+1, X²+X+1, X³+X+1, X³+X²+1` are
`1, 1, 1, X, X`. The second has remainders `1, 1, 1, X², X²`
on the same list and `X³+1, X³+X²+X, X³+X+1` modulo the
three irreducible quartics `X⁴+X+1, X⁴+X³+1, X⁴+X³+X²+X+1`.
For `m=8`, the products for the first evaluation have no
degree-seven term, so their span contains no nonzero multiple
of the minimal polynomial of degree at most eight. For `m=7`
the span of the products contains just one nonzero such
multiple, `X(X⁷+X+1)`, since the coefficient of degree seven
must vanish. Its additional relation is
`x₃²+x₁²+x₀x₁`. All polar forms in the kernel still have
`x₀` as a common factor in their exterior-product representation
and have rank at most two. For the second evaluation the products
have degree at most six, and the preceding argument applies
unchanged in both degrees.

## Verification

The proofs above apply to their full stated ranges. The separate script
[check_four_column_deep_holes.py](code/check_four_column_deep_holes.py)
uses exact binary polynomial arithmetic to count line intersections
for six specified generators in extension degrees 4, 5, 7, 8 and 9.
It also checks the projective count by direct rank decoding of all
4,096 quotient vectors for the degree-four subfield example and all
32,768 quotient vectors for the degree-five example. The degree-five
example has 7,812 deep-hole cosets, and the degree-nine examples have
incidence coefficients 362 and 370. The finite checks validate those
instances. The counting argument proves the claims for arbitrary
codes or degrees as stated. The catalog lists the Lean statement as
pending and has no paired module. This attempt has not been
independently reviewed or formalized.

## Dead ends

The literal excess-radius question is settled by maximality, as the
earlier attempt observed. Its proposed equivalence with the radius
spectrum fails because radii can be smaller. The square assertion in
the catalog also conflicts with Byrne–Ravagnani's binary square example.
Their upper bound applies equally to rectangular codes.

For the binary five-by-four case, the radius-two ball has volume
33,016 and a covering would require at least 32,768 distinct points
per codeword on average. The sum of the ball volumes therefore cannot
rule out a covering. Accounting for overlap gives the positive lower
bound in Claim 2. The radius-three conclusion in these dimensions
also follows from Gadouleau–Yan, Corollary 2. Its proof counts one
overlap of size 560 per center after the first and gives an uncovered
fraction of at least `9424/1048576` here. Counting all pairs gives
`403/4096`, over ten times larger. The general half-distance bound loses strength as
the partial-spread cap grows. It does not decide which larger
rectangles admit a radius deficit. In the extension-field-linear
approach, lengthening a dual generator is also insufficient as a
test for maximal radius. The extra-column condition must avoid
translations of the syndrome hyperplanes by images of base-field
vectors, whereas maximal radius asks for avoidance of just the
syndrome hyperplanes.

## References and novelty check

- [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md)
  proves the maximality answer and a uniform growing-length Poisson
  approximation. Its truncation range gives no conclusion for
  `n=4,k=1`. Here the exact fixed-length formula shows that the
  coefficient of `Q^{-2}` need not be universal even within the
  Gabidulin family.
- Gadouleau and Yan, [Packing and Covering Properties of Rank Metric
  Codes](https://mrgadouleau.webspace.durham.ac.uk/wp-content/uploads/sites/187/2021/04/GY_IT2008-packing_covering_rank.pdf),
  published version, Propositions 5, 6 and 9, and Corollaries 2 and 9. I use
  the half-distance intersection count and specialize excess
  counting using the exact MRD pair distribution and the
  disjoint-row-space list cap.
- Byrne and Ravagnani, [Covering Radius of Matrix Codes Endowed with
  the Rank Metric](https://researchrepository.ucd.ie/server/api/core/bitstreams/48a97b21-2451-4fcc-91de-e5a73e79e0a2/content),
  published article via the university repository and arXiv v1
  Corollary 33 and Example 34. Gruica, Ravagnani, Sheekey and Zullo,
  [Generalised Evasive Subspaces](https://arxiv.org/pdf/2207.01027),
  v2, §6, gives the graph avoidance count for full distance.
- Bonini, Borello and Byrne, [Saturating Systems and the Rank-Metric
  Covering Radius](https://link.springer.com/article/10.1007/s10801-023-01269-9),
  published Theorems 3.5 and 4.3, supplies the equivalent syndrome
  viewpoint and first-moment bound. Fang, Wang and Wan, [On Deep
  Holes of Gabidulin Codes](https://www.sciencedirect.com/science/article/pii/S1071579718301023),
  journal abstract and [author copy](https://arxiv.org/pdf/1711.11202),
  §§3–4, give the maximal radius and interpolation-polynomial
  tests, including a binary dimension-one criterion for degree-two
  interpolants in Proposition 7. Their counts do not give the
  full deep-hole density for the four-column family here.
- Bartoli, Giannoni, Marino and Neri, [An Infinite Family of
  Non-Extendable MRD Codes](https://arxiv.org/html/2603.27748v2),
  v2, introduction and §5, use the generator lengthening condition
  discussed above. I also checked Marino, Neri and Vallefuoco,
  [Covering Radius of Rank-Metric Codes via Covering Lifts and Clubs](https://arxiv.org/html/2610.11926v1),
  v1, §5, and searched for “Gabidulin deep holes number exact rank
  distance n=4 k=1”, “Gabidulin hyperplane arrangement deep holes”
  and “rectangular MRD covering radius rank 2 excess”. I found no
  formula in terms of the kernel of multiplication, or extremal
  count for this parameter slice, in the sources examined.
