---
problem: gersho-conjecture-quantization
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I obtain $G_3>0.0778749847024$ for unrestricted quantization. More precisely,
I get the **strict** version in dimension three of Conway and Sloane's
conjectured regular-simplex lower bound (1985, equation (4)). This closes
over 57.6% of the sphere-to-BCC gap, up from 42.1% in
`2026-12-14-codex-scheduled.md`. The proof gives no explicit size for
the strict gap above the simplex value. Optimality of BCC
remains open.

## Approach

The previous proof stopped at Voronoi edges. I integrate once more,
to vertices, using a function affine in the sum of squared side lengths
of the triangle dual to an edge. Its coefficients come from the tangent
to an integral on a regular tetrahedron. This choice handles **signed**
heights at a vertex by a barycentric identity, even when the circumcenter
lies outside the tetrahedron. The same identity makes the obstruction to
reaching BCC visible.

## Claims

Put $U=48/43$, $W=54/43$, $c=\sqrt{3U/4}$, and define for $w,u>0$
$$
j(w,u)=\frac{2}{\sqrt w\sqrt{3u/4}(\sqrt w+\sqrt{3u/4})},
\qquad
J(w,u)=\int_0^1 j(u+(w-u)v^2,u)\,dv .
$$
Write $\tau=1/J(W,U)$, $B=4\pi/3$ and $L=(B\tau)^{-2/3}/5$.

1. **[proved]** Every $N$-point codebook for the uniform unit cube satisfies
   $N^{2/3}D_N/3\ge L$. This is the three-dimensional Conway–Sloane
   benchmark, with $0.0778749847024<L<0.0778749847025$.
2. **[proved]** In fact $G_3>L$. Thus even a sequence of arbitrary
   codebooks cannot approach the regular-simplex value.

## Details

### Claim 1. The periodic inequality

For a periodic set of sites of density $\rho$ with finitely many distinct
sites per period, write $D$ for spatial mean squared distance to the set.
It suffices to prove
$$
D-1+4\pi\beta\tau\rho\ge0,\qquad \beta=2/15. \tag{1}
$$
Indeed dividing site coordinates by $\lambda$ gives
$D\ge\lambda^2-4\pi\beta\tau\rho\lambda^5$. Take
$\lambda^3=1/(B\tau\rho)$. Integer translates of the cube codebook
can only decrease its distortion and have density at most $N$.

We may take sites in general position locally. Enlarge the period first
so that its shortest nonzero translation exceeds ten times the covering
radius. Perturb all representatives independently by arbitrarily small
amounts. Only finitely many nearby incidences per period matter, with
distinct representatives, so we can exclude coplanar quadruples,
cospherical quintuples and tangencies or vertex coincidences with a
fixed radial cutoff. The excluded conditions are proper algebraic
conditions. Periodic distances converge uniformly as the perturbation
vanishes. All cells are bounded and only finitely many neighbors can
cut a cell. Count incidences modulo translations.

Set $R=7/6$, $V=R^2$. With a cell's site at the origin let $r$ be
the distance to its boundary along a ray. Integrate
$$
p(r)=r^5/5-r^3/3+\beta\tau
$$
in solid angle. Polar integration, addition over sites and division
by period volume give the left side of (1). Since $p(R)>0$ (checked
below) and $p'(r)=r^2(r^2-1)$, dropping all rays with $r>R$ leaves
a lower bound. The discarded terms dominate the integral of
$({\rm dist}^2-1)$ over the region where distance to the sites exceeds
$R$, with the same volume normalization.

On a facet use in-plane displacement $y$ from the midpoint of the two
sites and half their distance $h$. Write $w=r^2=h^2+|y|^2$. By radial
projection the solid angle element is $h\,dy/r^3$. The facet integrand is
$$
\beta h\left(\tfrac32 w-\tfrac52+\tau w^{-3/2}\right).
$$
It is the planar divergence of $(\beta h/2)y\,P(w,h^2)$, where
$$
P(w,l)=\tfrac34(w+l)-\tfrac52
  +\frac{2\tau}{\sqrt w\sqrt l(\sqrt w+\sqrt l)}.
$$
Indeed $P$ averages the expression in parentheses along
$w'=l+(w-l)x$, $0\le x\le1$. The identity holds even for midpoints
outside the facet. Apply the divergence theorem to the facet clipped
by $w\le V$. The new circle boundary has nonnegative flux since
$P(V,h^2)>0$ for $0<h\le R$. To see this, put $a=h/R$ and replace
$\tau$ by the lower bound $0.9825$. The resulting convex function
$3V(1+a^2)/4-5/2+2(0.9825)/(R^3(a+a^2))$ has a tangent at $0.79$
of positive slope and intercept above $0.01$. Also
$p(R)=\beta R^3 P(V,V)>0$.

### From a triangle to its edge integral

The three sites tied along an edge form a triangle of area $K$, angles
$A,B',C$ and circumradius $s$. Write $u=s^2$ and
$t=\sum_{\rm sides}({\rm length})^2/9\le u$. Indeed the sum is
$9u$ minus the squared norm of the sum of the three site vectors
relative to their circumcenter. Along the edge use signed height $z$
above the triangle plane, so $w=u+z^2$.

For the side opposite angle $X$, $h=s\sin X$ and the outward conormal
component of $y$ on the corresponding facet is $s\cos X$. The third
site cuts the bisector plane in its own direction, so this is the
**signed** distance from the triangle circumcenter to the side. The
two facet copies contribute equally. The total edge integrand is
$\beta K E$, with
$$
 E=\frac{\sum_X\sin X\cos X\,P(w,u\sin^2 X)}{\sum_X\sin X\cos X},
 \qquad \sum_X\sin X\cos X=K/u .
$$
We will use
$$
\frac{\sum_X\sin X\cos X\,u\sin^2 X}{\sum_X\sin X\cos X}
=u\left(\tfrac12+2\prod_X\cos X\right)=\tfrac34(3t-2u).
$$
These identities follow from $K=2u\prod_X\sin X$,
$\sum_X\sin(2X)=4\prod_X\sin X$, $\sum_X\sin(4X)=-4\prod_X\sin(2X)$
and $\sum_X\sin^2 X=2+2\prod_X\cos X$.

Define
$$
 f(w,u)=P(w,3u/4)=\tfrac34 w+\tfrac9{16}u-\tfrac52+\tau j(w,u).
$$
Then for $w\le V$,
$$
 E\ \ge\ f(w,U)+(3t-2u-U) f_u(w,U). \tag{2}
$$
For nonobtuse triangles this is just the tangent in $l$ at $c^2$,
using convexity of $P(w,l)$ from its integral representation.

Here is the signed check for obtuse triangles. Put $x=c/\sqrt w>0.78$,
$a_X=s\sin X/\sqrt w$ and $b(q)=1/(\sqrt q+q)$ for $q>0$.
After subtracting the tangent, (2) reduces to
$\sum_X\cos X\,g_x(a_X)\ge0$, where
$$
g_x(a)=\frac1{1+a}-a[b(x^2)+(a^2-x^2)b'(x^2)] .
$$
This is nonnegative by convexity of $b$, and strictly convex in $a$
by differentiation, with minimum zero at $x$. Order $A\le B'<C$,
$C>\pi/2$. Then $a_A\le a_C$, $a_A\le1/\sqrt2$,
$\cos A\ge 7/10$ and $-\cos C\le1-2a_A^2$ since
$A\le(\pi-C)/2$. If $a_C\le x$, the $A$ term offsets the $C$ term
by monotonicity and $\cos A\ge-\cos C$. Otherwise $x<1$ and
$$
g_x(a_C)\le g_x(1)\le g_{0.78}(1),\qquad
g_x(a_A)\ge g_{0.78}(a_A).
$$
The last comparisons follow by differentiating the tangent with respect
to its point of contact. For $g=g_{0.78}$ use
$(7/10)g(a)>(1-2a^2)g(1)$ for $a\ge0$. Replacing $g(a)$ by its tangent
at $0.67$ leaves a quadratic difference with minimum above $0.005$.
This proves (2).

### An affine primitive and the vertex sum

Let
$$
 H(w,u)=\int_0^1 f(u+(w-u)v^2,u)\,dv
       =w/4+17u/16-5/2+\tau J(w,u).
$$
For an equilateral triangle, $zH(u+z^2,u)$ is the exact primitive
of the normalized edge integrand. Linearize in the second argument
about $U$ and substitute $t$ there instead of $u$. This gives
$Q(w,t)=H(w,U)+(t-U)H_u(w,U)$. Through the scalar checks below,
unmarked derivatives are evaluated at $(w,U)$. The scalar inequalities proved below are
$$
\begin{aligned}
 &H_u<0,\quad M=H_{wu}>0,\quad
 C_*(w):=H_w-f_u-(w-U)M>0,\\
 &Q(w,8w/9)\ge0\quad\text{with equality only at }w=W,\qquad
 Q(V,V)>0
\end{aligned} \tag{3}
$$
for $0<w\le V$.

Differentiating $v f(u+(w-u)v^2,u)$ in $v$ and integrating gives
$f=H+2(w-u)H_w$. Using this identity and its $u$ derivative, the
right side of (2) minus $d[zQ(u+z^2,t)]/dz$ equals
$$
2(u-U)^2 M+
2(u-t)\big[C_*(w)+(w-u)M\big]. \tag{4}
$$
Both terms are nonnegative. Equality demands $u=t=U$.
Then the three equal-length radius vectors sum to zero, so their
pairwise dot products are $-U/2$ and the triangle is equilateral.

Integrate along each clipped edge. At a radial cutoff endpoint, outward
signed height is nonnegative and $Q(V,t)\ge Q(V,V)>0$ since $t\le u\le V$.
At an actual Voronoi vertex with $w<V$ the four tied sites form a
tetrahedron of volume $T$. Denote the site vectors from the vertex
by $p_i$ and their sum by $S$. For face $i$ opposite $p_i$ write
$K_i,t_i$ for its triangle data. The endpoint sign gives height $z_i$
from that face to the vertex, positive toward the opposite site,
because the opposite site cuts off the edge in this direction. Thus
$K_i z_i=3T\lambda_i$ for the barycentric coordinates of the vertex,
possibly negative. As $\sum\lambda_i p_i=0$, $\sum\lambda_i=1$ and
$|p_i|^2=w$,
$$
9\sum_i\lambda_i t_i
=\sum_{j<k}|p_j-p_k|^2-\sum_i\lambda_i\sum_j|p_i-p_j|^2
=16w-|S|^2-8w .
$$
By affinity, the total endpoint term is exactly
$$
 3\beta T\left[Q(w,8w/9)-\tfrac19 |S|^2 H_u(w,U)\right]. \tag{5}
$$
It is nonnegative, with equality only at $w=W$, $S=0$.
This proves (1) subject to (3).

### Scalar inequalities

For $0\le y,v\le1$ we have
$$
 j(w,u)=\int_0^1 [yw+(1-y)3u/4]^{-3/2}\,dy,\qquad
 J(w,u)=\int_0^1\int_0^1 [aw+du]^{-3/2}\,dy\,dv
$$
where $a=yv^2$, $d=(3+y)/4-a$. In particular $M>0$, $H_{ww}>0$,
and
$$
 0<-H_{wwu}\le\tfrac72\min(H_{ww}/U,M/w).
$$
All differentiations are on the positive quadrant with locally uniform
bounds. The checker certifies these endpoint inequalities using the series in the Verification section.
$$
 H_u(V,U)<-0.017,\qquad Q(V,V)>0.0008,\qquad C_*(V)>0.002.
$$
Thus $H_u<0$ throughout. For $A_*(w)=Q(w,8w/9)$,
$$
 A_*''=H_{ww}+\tfrac{16}9 M+(8w/9-U)H_{wwu}>0
$$
because $(7/2)(8V/9-U)<U$. We have $8W/9=U$,
$W/4+17U/16=3/2$ and $\tau J(W,U)=1$, so $A_*(W)=0$.
Its derivative there vanishes by homogeneity of $J$ of degree $-3/2$,
giving the required minimum.

For $U\le w\le V$,
$$
 C_*'=H_{ww}-f_{wu}-M-(w-U)H_{wwu}<0.
$$
Indeed $(7/2)(w-U)<w$ and
$H_{ww}\le\tau j_{ww}(U,U)/5<0.22\tau$
while $f_{wu}\ge\tau j_{wu}(V,U)>0.36\tau$ by the integral formulas
(the $1/5$ is the integral of $v^4$). This proves positivity there.

For $0<w<U$ it suffices that $H_w-f_u>0$. In the integral for $J_w$
replace the weight $v^2$ by $v$, giving a lower bound since $j_w<0$.
The result is $-[j(w,U)-j(U,U)]/[2(U-w)]$. With $r=\sqrt w$,
$b_0=\sqrt{3/4}$, direct substitution gives
$$
 H_w-f_u\ge-\tfrac5{16}+\frac{\tau j(w,U)}{2U}
 \left[1+\frac{c}{r+c}-
 \frac{1+c/(r+\sqrt U)}{1+b_0}\right].
$$
The bracket decreases with $r$ since $c<\sqrt U$. At $r=\sqrt U$
the bracket is positive and the entire lower bound exceeds $0.008$.
Since $j$ also decreases with $r$, this finishes (3).

### Why the constant is the simplex benchmark

In a regular tetrahedron of circumradius $\sqrt W$, a face has
circumradius $\sqrt U$ and an edge has half-length $c$. Take the small
tetrahedron whose successive vertices are a site, an edge midpoint,
a face center and the tetrahedron center, along a flag. Write $m$ for
its volume and $\omega$ for its solid angle at the site. Its base
opposite the site is in the perpendicular bisector plane at height $c$.
Uniform area on this base is obtained by taking a uniform point on the
segment from face center to tetrahedron center, then moving from the
midpoint of the original edge toward that point by a fraction $\sqrt y$
with $y$ uniform on $[0,1]$. The squared radius on the base is exactly
$aW+dU$ above. Radial projection thus gives $\omega=3mJ(W,U)$.
Uniform volume in the small tetrahedron has mean squared radius
$(3/5)\mathbb E[aW+dU]=3/5$, since
$(3/2)\mathbb E[aW+dU]=W/4+17U/16=3/2$.

Conway and Sloane's hypothetical cell fills all solid angles with
$4\pi/\omega$ copies of this piece, allowing fractional multiplicity.
Its volume is $4\pi m/\omega=B\tau$, giving normalized moment $L$
as claimed. This identifies the exact expression independently of
the rounded entries of their table.

### Claim 2. Excluding limiting equality

Suppose $G_3=L$. Periodize asymptotically optimal cube codebooks and
divide the site coordinates by $\lambda=(B\tau N)^{-1/3}$. The left
side of (1) tends to zero since $D\le3/5+o(1)$ and the site charge
$4\pi\beta\tau\rho$ is at most $2/5$. The cubic periods tend to infinity.

**Uniform local bounds.** On each of these large flat tori minimize
the integral of squared distance plus $P_0=4\pi\beta\tau$ per site,
allowing the number of sites to vary. A minimizer exists since the
charge bounds the count by comparison with the initial configuration,
and at each fixed count the torus is compact. Duplicates cannot help.
By (1) the normalized excess above one still tends to zero.
The covering radius is at most 3. Otherwise inserting a site at a hole
of radius 3 saves at least $3B>P_0$ on its unit ball alone.
There is a uniform positive separation as well. Removing one of two
sites at distance $\delta$ increases the integral by at most
$27B(6\delta+\delta^2)$ by assigning its cell to the other, and saves
$P_0$. Thus after generic perturbations tending to zero we can assume
a common separation bound, covering radius at most 4, and vanishing
normalized excess. Perturbations by $\epsilon$ change distances by at
most $\epsilon$.

**Localizing the remainders.** The strict endpoint and cutoff tests
above persist for all cutoffs in a neighborhood of $R$ by continuity
(the minimum at $W$ is unchanged). Fix two such cutoffs $R_-<R<R_+$
with $\sqrt W<R_-$. Use generic perturbations for both. For the smaller
cutoff retain the nonnegative density
$(\operatorname{dist}^2-1){\bf1}_{\{\operatorname{dist}>R_-\}}$ from
discarded rays. For the larger retain (5) as point masses at vertices
inside the cutoff and (4) times $\beta K$ as length density on clipped
edges. By the proof of (1), the sum of these three measures has mass
per unit volume tending to zero. After translations and subselection
their mass tends to zero on every fixed ball. Indeed the expected mass
on a ball under uniform translation is its volume times the mean density,
so one can even choose balls of radii tending slowly to infinity.

Pass to a local limit of the translated sites in $\mathbb R^3$. Common
separation bounds the count on bounded sets, so this follows by diagonal
subselection of positions in bounded half-open unit boxes, keeping
labels as sites approach box boundaries. Separation prevents duplicate
limits. The covering bound gives locally uniform convergence of distances,
hence the limit has covering radius at most $R_-$ by the first retained
density. A larger distance at any point would give a fixed positive
mass on a neighborhood in all sufficiently late configurations.

**Tetrahedra in the limit.** In the generic configurations the convex
hulls of four sites tied at a Voronoi vertex are tetrahedra with empty
open circumballs. They cover space with disjoint interiors. For clarity,
at a point $y$ maximize $\operatorname{dist}(x)^2-|x-y|^2$ over $x$,
which is possible by the covering bound. At a maximum, $y$ lies in the
convex hull of the nearest sites to $x$, since otherwise a separating
direction increases all the active affine functions in the minimum
$\min_p (|p|^2-|y|^2+2x\cdot(y-p))$ over sites $p$. Only finitely
many sites matter locally.
The hulls of dimension below three have empty interior and the hulls
are locally finite, giving coverage by closed tetrahedra. A sphere of
center $x$ and radius $r$ with empty interior gives an affine function
$\ell(p)=2x\cdot p+r^2-|x|^2\le |p|^2$ on all sites, tight on the
sphere. On the hull of its tied sites this function dominates every
other such affine function by interpolation. Thus two tetrahedra
overlapping in their interiors would have the same sphere.

Each tetrahedron has diameter at most 8. On bounded sets pass again to
a subsequence fixing which local quadruples occur, and take limits of
the circumcenters. The nonflat limiting tetrahedra still cover space
with disjoint interiors. Indeed locally there are only boundedly many
tetrahedra, flat limits cannot cover an open set, and an interior
overlap persists under perturbation. Each limiting sphere is empty
inside, and its radius is at most $R_-$. Hence the corresponding
vertices eventually contribute to (5) at cutoff $R_+$. For every
nonflat limit the volume stays positive, so (5) forces radius
$\sqrt W$ and center equal to the centroid.

There cannot be another limiting site on such a sphere. Otherwise the
convex hull of the sphere sites strictly contains the tetrahedron by
strict convexity of the ball. A different nonflat limit tetrahedron
must meet the enlarged hull in an open set. The same affine comparison
forces it to have this very sphere. Both would contain its center in
their interiors since it is their centroid, a contradiction.

Consequently at each face of each nonflat limit tetrahedron a segment
of Voronoi edge of positive length persists inside the larger cutoff.
Indeed at the center just the four sites tie, with a positive distance
gap to all others by local finiteness. Moving a short way normally away
from the opposite site keeps the face triple tied and makes that fourth
site farther. The same holds for a common small length in the approximants
by convergence of centers, gaps and face normals. Since face areas
stay positive, the vanishing edge remainder (4) forces $u=t=U$ on
every such face. Every nonflat limit tetrahedron is therefore regular.

Finally these regular tetrahedra meet face to face. At a common point
the two affine functions agree by the comparison in both directions.
Any vertex with positive coefficient in a convex representation there
must then lie on both spheres, so the intersection is the hull of the
shared vertices. Around any edge the interior dihedral angles must sum
to $2\pi$, impossible since $\pi/3<\arccos(1/3)<2\pi/5$
(use $\cos(2\pi/5)=(\sqrt5-1)/4$). This contradicts limiting equality.

## Verification

Run `python3 attempts/gersho-conjecture-quantization/code/check_tetrahedron.py`
with the standard library. The [checker](code/check_tetrahedron.py)
uses rational intervals, integer square roots and Machin's formula
with alternating series for $\pi$. It checks the tangent tests, the
scalar inequalities quoted above, $0.982560775157<\tau<0.982560775158$,
the displayed enclosure of $L$ and the gap fraction against
$B^{-2/3}/5$ and $19/(192\sqrt[3]2)$.

Here is the integral certificate. Integrate first in $v$ in the double
integral for $J$, then set $x=1-y$, $p=1-3U/(4w)$. Write
$$
 I_{abm}=\int_0^1\frac{x^a(1-x)^b\,dx}{(1-x/4)(1-px)^{m/2}}.
$$
At $u=U$ the formulas used are
$$
\begin{aligned}
 J&=I_{001}/(U\sqrt w),&
 J_w&=-I_{013}/(2Uw^{3/2}),\\
 J_u&=-J/U-3I_{103}/(8Uw^{3/2}),&
 J_{wu}&=-J_w/U+9I_{115}/(16Uw^{5/2}).
\end{aligned}
$$
These follow by differentiating the integrated expression with
$U$ treated as variable. At $w=W,V$, $0<p<2/5$. Multiply the two
denominator-factor expansions through degree 63. The binomial
coefficients for $m\le5$ are at most those for exponent 3, hence
at most $(n+1)^2$ in degree $n$. The product coefficient is bounded
by $(n+1)^3(2/5)^n$, whose successive ratio is below $1/2$ from
$n=64$ onward. Twice that first omitted majorant bounds the integrated
tail. All tests passed. The previous `check_ridge_bound.py` also passed.

These computations certify only scalar inequalities. The geometric
proof and compactness argument are unrefereed. The problem has
`lean_status: pending` and I found no paired frozen Lean module.
No formal resolution is claimed.

## Dead ends

- The direct attempt to reach BCC by nonnegativity of the local
  tetrahedral contributions fails. Take the regular tetrahedron at
  the scale used above. Every face has $t=u=U$, all the tangencies
  along its edges are equalities, and (5) vanishes. Decreasing $\tau$
  to target BCC makes $H(W,U)$ strictly negative, so even integrating
  the original edge expression from each face center to the tetrahedron
  center gives a negative sum. Such a local configuration is realizable
  with four sites repeated at large period. Quantifying the cost of the angle mismatch
  would require controlling several tetrahedra together.
- A primitive depending on $w$ alone has no freedom to exploit the
  squared centroid offset in (5). The affine dependence on $t$ uses
  precisely the barycentric identity for the four faces. A nonlinear
  substitution would require new control of the negative weights.

## References

- `2026-12-12-codex-new-r1-f.md` on rectangular layers,
  `2026-12-12-claude-opus-5-5-gruber-3d-obstruction.md` on the
  insufficiency of cell volume and face count, and
  `2026-12-14-codex-scheduled.md` on the signed edge bound
  $0.07763070267$. I use its periodization and facet divergence, then
  replace its pointwise sign test with (2)–(5).
- J. H. Conway and N. J. A. Sloane,
  [A Lower Bound on the Average Error of Vector Quantizers](https://neilsloane.com/doc/Me115.pdf),
  IEEE Trans. Inf. Theory 31 (1985), 106–109, published equation (4)
  and Section II. Their regular-simplex construction specifies the
  conjectured number. The contribution claimed here is a proof and
  strictness for dimension three only.
- S. Torquato, [arXiv:1009.1443](https://arxiv.org/pdf/1009.1443),
  equations (97)–(99) on the sphere bound and Table VII on the
  conjectured benchmark. O. Ordentlich,
  [arXiv:2506.19791](https://arxiv.org/pdf/2506.19791), Section II-B1,
  equation (53), also treats the latter as conjectural.
- R. Choksi and X. Y. Lu, [arXiv:1806.07591](https://arxiv.org/pdf/1806.07591),
  Section 6 on a cell-based strategy. S. Luo and B. Xie,
  [arXiv:2610.26553](https://arxiv.org/pdf/2610.26553), Theorems 1.2,
  1.4 and 1.5 on stability and two sites per rectangular period.
  The present lower bound is weaker than BCC but has no such restrictions.
- Novelty check included web searches for 3D Gersho lower bounds,
  BCC periodic stability, Voronoi tetrahedra, Conway–Sloane quantization
  and the regular-simplex conjecture including the rounded value
  0.077875. I found no proof of the three-dimensional bound in the
  sources checked. I make no priority claim.
