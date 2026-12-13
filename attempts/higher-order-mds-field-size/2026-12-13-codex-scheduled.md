---
problem: higher-order-mds-field-size
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I tested whether projecting rational points of a twisted cubic over a quadratic extension can close the gap between quadratic and cubic field size. Chord and tangent centers force a loss from $q+1$ available parameters to $O(\sqrt q)$. For the characteristic-two family that Pavese and Riet construct over cubic extensions, every quadratic-extension version loses at least $q/16$ finite parameters. Separately, exact searches determine the minimum fields for lengths 6 through 9.

## Approach

An $\mathrm{MDS}(3)$ generator in dimension three is an arc whose three secants through disjoint pairs never concur, by Feneux–Neri–Santonastaso, Lemma 2.2. I looked for quadratic-extension projections of large subsets of a base-field twisted cubic. Controlling concurrency via its common projected point yields product or sum constraints for special centers. For a center that works in characteristic two over cubic extensions, the quadratic case gives two intersecting affine spaces of secant ordinates. For the unrestricted finite-length problem, every candidate arc can be put in a fixed projective frame, allowing an exact search over all projective equivalence classes.

## Claims

1. **[proved]** Let $F=\mathbb F_q$, let $K/F$ be a finite extension, and let $D(t)=(1:t:t^2:t^3)$ with $D(\infty)=(0:0:0:1)$. Suppose projection from a non-$F$-rational point on an $F$-rational chord of $D$, a chord joining quadratic conjugates, or a tangent at an $F$-rational point gives an $n$-point $\mathrm{MDS}(3)$ arc from $D(\mathbb P^1(F))$. In the three cases, respectively,
   $$
   \binom{n-2}{2}\le 2(q-1),\qquad
   \binom n2\le 2(q+1),\qquad
   \binom{n-1}{2}\le 2q
   \quad(n\ge 4).
   $$
   In particular these center classes over quadratic extensions require field size $\Omega(n^4)$.
2. **[proved]** Let $q=2^h\ge16$, $K=\mathbb F_{q^2}$, and $\lambda\in K\setminus\mathbb F_q$. If the points $(1:u^2:u^3+\lambda u)$ for $u\in S\subseteq\mathbb F_q$ give an $\mathrm{MDS}(3)$ arc, then $|S|\le 15q/16$. The same bound on finite parameters applies when the point $(0:0:1)$ is also included. For the full $q+1$-point family, over any finite extension of $\mathbb F_q$, the condition holds exactly when $\lambda$ has degree at least three over $\mathbb F_q$.
3. **[proved]** By exact finite enumeration with explicit generator matrices,
   $$
   q^*(6,3,3)=11,\qquad q^*(7,3,3)=23,\qquad q^*(8,3,3)=32,\qquad q^*(9,3,3)=61.
   $$

## Details

### 1. Chord and tangent centers

A change of parameter in $\mathrm{PGL}_2$ induces a projectivity of the twisted cubic by the action on homogeneous cubics in two variables. Extending the field preserves ranks and concurrence. Move the two endpoints of the chord to $0,\infty$. If the endpoints are $F$-rational, the remaining $F$-rational parameters belong to $F^*$. For quadratic conjugate endpoints $\alpha,\alpha^q$, the map $t\mapsto(t-\alpha)/(t-\alpha^q)$ takes $\mathbb P^1(F)$ bijectively to the norm-one subgroup of $\mathbb F_{q^2}^*$, including the image $1$ of $\infty$. This follows by taking $q$-th powers and using injectivity of the fractional linear map. Use a common extension field if necessary.

In either coordinate system the center on the chord has the form $(1:0:0:\gamma)$, provided it differs from the endpoints. The quotient is $(X_1:X_2:X_3-\gamma X_0)$, so an eligible nonzero finite parameter $u$ has affine coordinates $(u,u^2-\gamma/u)$. This formula also handles an imaginary chord center at one of its endpoints: exchange $0$ and $\infty$ if necessary and take $\gamma=0$. A secant with endpoint parameters $u,v$, sum $s$ and nonzero product $p$, has equation
$$
y=(s+\gamma/p)x-p-\gamma s/p.
$$
For a fixed $p$, all such lines contain $(\gamma/p,\gamma^2/p^2-p)$. The distinct unordered pairs with that product are disjoint since a parameter $u$ determines its partner $p/u$. At most two pairs can have any one product. Count the pairs in $F^*$ and in the norm-one group, respectively. Excluding the two rational chord endpoints costs at most two parameters. Neither endpoint of the imaginary chord was selected.

For a tangent, move its rational contact parameter to $\infty$. Its center is $(0:0:1:\gamma)$, and the finite projection has affine coordinates $(u,u^3-\gamma u^2)$. For two parameters with sum $s$ and product $p$, the secant has equation
$$
y=(s^2-p-\gamma s)x+p(\gamma-s).
$$
For fixed $s$ all these lines contain $(\gamma-s,(\gamma-s)(s^2-\gamma s))$. Distinct pairs with that sum are disjoint, so counting at most two per sum gives the bound after omitting the contact point.

### 2. The quadratic version of the characteristic-two construction

Write $F=\mathbb F_q$. The finite points are the image in Pavese–Riet, Theorem 2.3, after permuting coordinates and subtracting $\lambda$ times the constant coordinate from the $u^2+\lambda$ coordinate. The same coordinate change works over the quadratic extension. The trace $T=\lambda+\lambda^q\in F$ is nonzero. Replacing $u$ by $\sqrt T\,v$ and rescaling the two affine coordinates replaces $\lambda$ by $\lambda/T$, so assume $T=1$. Then $\lambda^2=\lambda+\delta$ for $\delta\in F$. Write $\operatorname{tr}$ for the absolute trace of $F$ to $\mathbb F_2$.

For a secant with endpoints $u,v\in F$, put $s=u+v\ne0$ and $p=uv$. Its slope and intercept are
$$
m=s+(p+\lambda)/s,\qquad b=(p^2+\lambda p)/s.
$$
These follow by substituting $v=u+s$ or evaluating the line at both endpoints. There are no collinear triples: with one endpoint $u$ fixed, the slopes have distinct $\lambda$ coefficients $1/(u+v)$. For a specified $s$, the products that occur for unordered distinct pairs are exactly $p$ with $\operatorname{tr}(p/s^2)=0$, each identifying one pair. Indeed the equation for an endpoint modulo scaling by $s$ is $z^2+z=p/s^2$, and $z\mapsto z^2+z$ has kernel $\{0,1\}$ and image the trace-zero subspace.

At $x=R+\lambda$, the ordinate of the secant is
$$
sR+\frac{p^2+Rp+\delta}{s}+
\lambda\left(s+\frac{R+1}{s}\right).
$$
Choose two distinct nonzero pair sums $s,t$, and set $R=st+1$. The $\lambda$ coefficient is the same for both sums. Assume $R\ne0$ and put $c=R/s^2,\ c'=R/t^2,\ r=t/s$. When $\operatorname{tr}(c)=0$, the map from $p$ to the real part of the ordinate on the $s$-secants has fibers of size two over its image. When $\operatorname{tr}(c')=1$, the analogous map on $t$-secants is injective. To see this, scale the product by $R$. The map $z\mapsto z^2+z$ is restricted to $\operatorname{tr}(cz)=0$ or $\operatorname{tr}(c'z)=0$, respectively. Its kernel has size two or one as claimed.

The constant coefficients of the ordinate form affine subspaces of $F$ over $\mathbb F_2$. After multiplying them by $s/R^2$, the direction of the $s$-image is cut out by trace normals $1,\beta$, where $\beta^{q/2}+\beta=c$. Such $\beta$ exists because the map $b\mapsto b^{q/2}+b$ has kernel $\{0,1\}$ and trace-zero image. The normals are independent since $c\ne0$. They annihilate the direction because $\operatorname{tr}(z^2+z)=0$ and $\operatorname{tr}(\beta(z^2+z))=\operatorname{tr}(cz)$. The dimension of the image is $h-2$ by its fiber count, so these two normals suffice. The $t$-image in the same coordinates has the single normal $r$, since it is a translate of $(s/t)$ times the full trace-zero subspace. If $r\notin\langle 1,\beta\rangle_{\mathbb F_2}$, the three independent affine equations have exactly $q/8$ common solutions. Independence of trace normals gives independence of the functionals by nondegeneracy of the trace pairing.

To fulfill these requirements, choose any $r\in F\setminus\{0,1\}$, and put $s=1/a,\ t=r/a$. Then
$$
c=r+a^2,\qquad
c'=1/r+a^2/r^2.
$$
The two trace conditions become $\operatorname{tr}(r+a)=0$ and $\operatorname{tr}((1+a)/r)=1$. They give $q/4$ choices of $a$, since $1,1/r$ are independent trace normals. Discard $a=0$ and the (at most one each) solutions of $a^2=r$ and $a^4=r$. The first equality $a^2=r$ would give $R=0$. The second is equivalent to $r^{q/2}+r=c$, which would put $r$ in the two-element fiber $\{\beta,\beta+1\}$. The original choice of $r$ already excluded $0,1$. Since $q/4\ge4$, at least one $a$ survives.

Each of the $q/8$ common ordinates gives two $s$-secants and one $t$-secant concurrent at a point with $x\notin F$. The three lines are distinct by the arc property and cannot share endpoints there, since every finite selected endpoint has $x\in F$. A parameter occurs in at most one such $s$-pair and in at most one such $t$-pair, as its partner for any prescribed sum is unique. Its pair also determines a unique ordinate at the fixed $x$. Thus deleting a parameter can destroy at most two of the $q/8$ triples. Every $\mathrm{MDS}(3)$ subset deletes at least $q/16$ parameters, as claimed.

For the full family of $q+1$ points, degree one is ruled out by the secant count in the next section. For degree at least three, the collinearity determinants are of degree at most one in $\lambda$. The determinants testing three disjoint secants are of degree at most two. In fact every finite secant has a row of line coefficients $(b,m,1)$ linear in $\lambda$, and the single possible secant through $(0:0:1)$ has row $(u^2,1,0)$ independent of $\lambda$. With three finite secants, the constant last column bounds the degree by two. With a secant through $(0:0:1)$, its constant row gives the same bound. Pavese–Riet's cubic-extension result ensures that each of the testing polynomials is nonzero. Thus the polynomials remain nonzero at all elements of degree at least three.

### 3. Exact finite enumeration

On a secant the intersections with all disjoint secants are distinct and lie off its two endpoints. Hence $q-1\ge\binom{n-2}{2}$. For the first two lengths this leaves only the fields in the table before the first witness. For lengths eight and nine we use heredity and the preceding length's minimum.

| Length | Prime powers excluded by exact enumeration after these reductions | Witness field |
|---|---|---:|
| 6 | $7,8,9$ | 11 |
| 7 | $11,13,16,17,19$ | 23 |
| 8 | $23,25,27,29,31$ | 32 |
| 9 | $32,37,41,43,47,49,53,59$ | 61 |

Every arc with at least four points contains a projective frame. In standard coordinates its frame is $(1:0:0),(0:1:0),(0:0:1),(1:1:1)$. A further point avoids the six frame secants exactly when it can be written $(x:y:1)$ with $x,y\notin\{0,1\}$ and $x\ne y$. The code recursively visits these candidates in order. It eliminates exactly the extensions lying on an old secant or on a line from an old vertex to the external intersection of two disjoint old secants, when that old vertex is different from those secants' four endpoints. These are exactly the two kinds of violation involving a new vertex. The search can restrict the smallest additional point to an orbit representative under the 24 frame permutations. For any admissible arc, minimize the first additional point across all ordered choices of four frame vertices. That point is first in its orbit under the 24 frame permutations. Also, exchanging it with any of the four frame vertices and renormalizing cannot yield a smaller additional point, even after permuting the new frame. The code enforces both restrictions. It constructs transformations by scaling the three basis columns so that their sum is the fourth frame point.

The witness columns after the frame are $(x,y,1)^\top$ with the following $(x,y)$.

| Field | Pairs |
|---|---|
| $\mathbb F_{11}$ | $(2,3),(7,4)$ |
| $\mathbb F_{23}$ | $(2,3),(6,4),(19,18)$ |
| $\mathbb F_{32}=\mathbb F_2[z]/(z^5+z^2+1)$ | $(2,3),(4,8),(17,21),(27,24)$ |
| $\mathbb F_{61}$ | $(2,3),(9,36),(27,55),(40,58),(43,48)$ |

In extension fields each integer encodes the coefficients of a polynomial in base $p$, lowest degree first.

## Verification

The catalog entry has `lean_status: pending` and no paired Lean statement. The projection bounds use the written $\mathrm{MDS}(3)$ condition and the cited incidence equivalence. They are mathematical proofs in this file. The finite minima depend on exhaustive exact computation.

From the repository root, compile the exact search and run the following commands. The optional fourth argument encodes the low coefficients of the monic extension polynomial. The field constructor tests invertibility of every nonzero element.

```sh
src=attempts/higher-order-mds-field-size/code
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$src/exhaust_small_arcs.cpp" -o /tmp/mds3-small
/tmp/mds3-small 7 1 6
/tmp/mds3-small 2 3 6 3
/tmp/mds3-small 3 2 6 1
/tmp/mds3-small 11 1 6
/tmp/mds3-small 11 1 7
/tmp/mds3-small 13 1 7
/tmp/mds3-small 2 4 7 3
/tmp/mds3-small 17 1 7
/tmp/mds3-small 19 1 7
/tmp/mds3-small 23 1 7
/tmp/mds3-small 23 1 8
/tmp/mds3-small 5 2 8 2
/tmp/mds3-small 3 3 8 7
/tmp/mds3-small 29 1 8
/tmp/mds3-small 31 1 8
/tmp/mds3-small 2 5 8 5
/tmp/mds3-small 2 5 9 5
/tmp/mds3-small 37 1 9
/tmp/mds3-small 41 1 9
/tmp/mds3-small 43 1 9
/tmp/mds3-small 47 1 9
/tmp/mds3-small 7 2 9 1
/tmp/mds3-small 53 1 9
/tmp/mds3-small 59 1 9
/tmp/mds3-small 61 1 9
python3 "$src/check_projection_and_witnesses.py"
```

The [independent incidence check](code/check_projection_and_witnesses.py) checks the witness matrices and replays 2,576 cases of the projection calculation over $\mathbb F_{16},\mathbb F_{32},\mathbb F_{64}$. It uses direct secant evaluation over each quadratic extension for every permissible norm $\delta$ and every ratio $r\ne0,1$, using one eligible $a$ per ratio. These are checks on the proof and the positive certificates. The negative finite cases use the separate [exhaustive search](code/exhaust_small_arcs.cpp). The longest exclusion, over $\mathbb F_{59}$, visited 1, 34, 73,321, 15,749,005, 11,775,963 and 0 search nodes at depths 4 through 9.

## Dead ends

The cubic-extension argument of Pavese and Riet uses three conjugates to make a quadratic equation vanish along an entire center line. Two conjugates do not force this conclusion. The trace calculation exhibits secant concurrences from the degree-two case missed by that argument. The resulting density bound leaves open positive-density subsets of the same characteristic-two family, so it leaves quadratic field size open in that family. I found no way to extend the chord and tangent estimate to arbitrary center lines, or to turn the earlier reciprocal-product interpolation bound for unrestricted arcs into a superquadratic lower bound. The unrestricted quadratic-to-cubic gap remains open.

## References

- [2026-12-12-codex-new-r1-e.md](2026-12-12-codex-new-r1-e.md) proves an interpolation bound for arbitrary arcs near secant saturation. The projection estimates here use a different restriction on the generator.
- J. Brakensiek, M. Dhar, and S. Gopi, “Improved Field Size Bounds for Higher Order MDS Codes,” *IEEE Trans. Inf. Theory* 70(10), 6950–6960 (2024), especially the field-size question and the cubic construction. [Author-linked full text](https://arxiv.org/html/2212.11262v2)
- E. Feneux, A. Neri, and P. Santonastaso, “Explicit higher order MDS codes of dimension three in every characteristic,” arXiv v1, Lemma 2.2, Proposition 2.3 and §§4.1–4.3. Their stronger conic lower bound and their bound for Reed–Solomon evaluation points in a subspace concern different classes. [Preprint](https://arxiv.org/html/2612.07795v1)
- F. Pavese and A.-E. Riet, “Higher order MDS codes from normal rational curves,” arXiv v1, Theorems 2.2–2.4 and §3. Their projections give $q$ or $q+1$ points over cubic extensions. [Preprint](https://arxiv.org/pdf/2611.41680v1)
- L. Eriksson, “Higher-Order MDS Codes Beyond Normal Rational Curves,” v1, §4. The full-set tangent and imaginary-chord obstructions over cubic extensions provide prior art for Claim 1. The estimates above quantify losses for arbitrary subsets and also cover rational chords. [Preprint](https://airr.science/papers/ARR-2026-3ACJ2P2NV98WCT7Q/versions/v1/)
- Z. L. Nagy and Z. Weiner, “Extremal secant size distributions in projective planes,” arXiv v1, §6. [Preprint](https://arxiv.org/html/2610.28541v1)
- I searched for “general position on level 2”, small-field rank-three $\mathrm{MDS}(3)$ minima, quadratic-extension twisted-cubic projections, and tangent and imaginary chord obstructions. I found the above literature, including the overlap with Eriksson, but found no finite minimum table or quadratic-extension density estimate for the Pavese–Riet characteristic-two family. Priority is unverified.
