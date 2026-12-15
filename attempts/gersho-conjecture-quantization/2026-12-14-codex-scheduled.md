---
problem: gersho-conjecture-quantization
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I get $G_3\ge 0.07763070267$ for unrestricted quantizers, closing over
42.1% of the gap from the sphere bound to BCC. The proof sums signed
contributions from all the cells meeting along a Voronoi edge. In every
dimension $d\ge3$ the same argument gives a relative improvement of order
$1/d$ over the sphere bound. BCC optimality remains open.

## Approach

As in `2026-12-12-codex-new-r1-f.md`, periodizing a cube codebook suffices.
I tried to prove the BCC inequality on the whole periodic tessellation.
The dodecahedron obstruction in
`2026-12-12-claude-opus-5-5-gruber-3d-obstruction.md` rules out relying
on cell volume and facet count alone. Instead, distribute the energy
minus a target to facets, then integrate a divergence on each facet.
This brings together *different* facets at each ridge (a face of
codimension two). In the normal plane to a ridge the sites lie on a circle.
An equilateral triangle on that circle determines the best constant for
the pointwise test below.

## Claims

Write $V_d$ for unit ball volume and $B_d=V_d^{-2/d}/(d+2)$ for the
sphere bound per coordinate. Set $b=\sqrt{3}/2$. For $0<a\le1$ put
$$
H_d(a)=(d-1)\int_0^1\frac{t^{d-2}\,dt}{\sqrt{1-(1-a^2)t^2}},
\qquad
\tau_d=\frac{b}{H_d(b)}
\left(\frac{d+1}{d+1/2}\right)^{d/2}.
$$

1. **[proved]** For every $N\ge1$ in the three-dimensional cube,
   $$
   \frac{N^{2/3}D_N}{3}\ \ge\
   L_3=\frac{7}{40}\left(\frac{3}{2\pi b(1+b)}\right)^{2/3}
   =0.07763070267\ldots .
   $$
   In particular $G_3\ge L_3$. The proof for dimension three needs no computer.
2. **[proved]** For every integer $d\ge3$ and every $N\ge1$ in the unit
   cube, $N^{2/d}D_N/d\ge L_d=B_d\tau_d^{-2/d}>B_d$.
   This uses two rational inequalities per dimension range, certified by
   [check_ridge_bound.py](check_ridge_bound.py).
3. **[proved]** The unrestricted quantization coefficient satisfies
   $$
   0.075364 < 2\log(4/3)-1/2
   \le\liminf_{d\to\infty}d(G_d/B_d-1)
   \le\limsup_{d\to\infty}d(G_d/B_d-1)
   \le 2(1-\gamma),
   $$
   with natural log and Euler's constant $\gamma$.

## Details

### Claims 1 and 2. From cells to facets

Fix a periodic set of distinct sites of density $\rho$ in $\mathbb R^d$
with finitely many sites per period. Its cells are bounded convex polytopes
since a finite covering radius exists and only bounded-distance neighbors
matter. Let $D$ be the spatial average squared distance to the set. Define
$$
\beta_0=\frac{2}{d(d+2)},\qquad
p(r)=\frac{r^{d+2}}{d+2}-\frac{r^d}{d}+\beta_0\tau_d.
$$
I will prove
$$
D-1+\rho dV_d\beta_0\tau_d\ge0. \tag{1}
$$
For each cell, with its site at the origin, integrate $p(r)$ in solid
angle with $r$ the radial distance to the boundary. The first two terms
integrate to the cell's squared error minus its volume by polar coordinates.
The constant contributes $dV_d\beta_0\tau_d$. Summing over one representative
per site orbit and dividing by period volume gives the left side of (1),
by translation invariance.

On a facet, let $h$ be half the intersite distance, $y$ the in-plane
displacement from the intersite midpoint, and $r^2=h^2+|y|^2$. The solid
angle element is $h r^{-d}\,dy$ by radial projection. The integrand
against facet area is therefore
$$
g_h(y)=h\left(\frac{r^2}{d+2}-\frac1d+\frac{\beta_0\tau_d}{r^d}\right).
$$
This is identical on the two sides. In the $(d-1)$-plane of the facet,
$$
g_h=\operatorname{div}_y(yf_h),\qquad
f_h(y)=\int_0^1 u^{d-2}g_h(uy)\,du.
$$
Indeed the divergence integrates the $u$-derivative of $u^{d-1}g_h(uy)$.
The identity is valid even if the midpoint falls outside the facet.

With $a=h/r$, direct integration gives
$$
\frac{(d-1)r^{d-1}}{\beta_0} f_h(y)
=F_r(a):=a r^d\left(\frac d2 r^2\,m(a)-\frac{d+2}{2}\right)
+\tau_d H_d(a),\qquad m(a)=\frac{d-1+2a^2}{d+1}. \tag{2}
$$
For clarity, let $U$ have density $(d-1)u^{d-2}$ on $[0,1]$ and put
$W=a^2+(1-a^2)U^2$. Then $m(a)=\mathbb EW$ and
$$
a\mathbb E W^{-d/2}=H_d(a)
=(d-1)\int_0^\infty (1+2as+s^2)^{-d/2}\,ds.
$$
The two substitutions in the expectation are $t=u/\sqrt{a^2+(1-a^2)u^2}$
and $u=a/(s+a)$, respectively. The last integral is convex in $a$,
so $F_r$ is convex on $(0,1]$.

For fixed $a$ the minimum in $r>0$ occurs at $r=m(a)^{-1/2}$.
Consequently $F_r(a)\ge0$ for all $r$ precisely when
$$
\tau_d\ge\frac{a\,m(a)^{-d/2}}{H_d(a)}
=\frac1{\mathbb E[(W/\mathbb EW)^{-d/2}]}.
$$
The right side increases with $a$. Indeed $W/\mathbb EW$ equals
$1+[(1-a^2)/m(a)](U^2-\mathbb E U^2)$, a contraction toward 1 as $a$
increases, and Jensen applies to the strictly convex negative power.
At $a=b$ the ratio is $\tau_d$, strictly below 1 by strict Jensen.
Thus
$$
F_r(a)\ge0\quad(0<a\le b,\ r>0). \tag{3}
$$

### The cutoff and the signs at a ridge

Set $M=71/100$, $c=3/5$ for $d=3,4$ and $c=19/25$ for $d\ge5$,
and $R=\sqrt{1+c/d}$. The scalar checks below give
$$
F_R(a)\ge0\quad(b\le a\le1),\qquad F_R(M)\ge F_R(1). \tag{4}
$$
Since $F_R(1)=p(R)/\beta_0$ and $p'(r)=r^{d-1}(r^2-1)$, the part
$r>R$ can be dropped from the original facet integral for a lower
bound. Apply the divergence theorem to each facet intersected with
$r\le R$, ignoring empty or zero-area intersections. On the circular
or spherical part of its boundary the outward normal is parallel to
$y$, so (3) and (4) give nonnegative flux there.

For all $0<r\le R$ we still have $F_r(M)\ge F_r(1)$. The difference
has the form $C+A r^d-B r^{d+2}$ with $A,B>0$ and
$C=\tau_d(H_d(M)-1)>0$, so its minimum on $[0,R]$ is at an endpoint.
By convexity, whenever $0<a\le M$ and $a\le a'\le1$,
$$
F_r(a)\ge F_r(a'). \tag{5}
$$
In fact $F_r$ is nonincreasing up to $M$ by the secant slope to 1,
and its maximum on $[M,1]$ is at $M$.

Consider a ridge shared by three cells. The sites form a triangle with
angles $A,B,C$ and circumradius $s$. Every point of the ridge projects
onto the circumcenter in the plane of the triangle, so $s\le r$.
For the facet dual to the side opposite $A$, $h=s\sin A$.
Its outward unit conormal in the facet points perpendicularly to that
side toward the third site, because the third site's distance inequality
cuts off that side of the bisector plane. Thus $y$ dotted with this
conormal equals the signed distance $s\cos A$ of the circumcenter from
the side, including a negative sign when $A$ is obtuse. The two copies
of the facet give equal flux. By (2), up to a common positive factor,
the total integrand on this ridge is
$$
\sum_{X=A,B,C}\cos X\,F_r(k\sin X),\qquad k=s/r\le1. \tag{6}
$$

For a nonobtuse triangle the cosine-weighted mean of the sines is at
most their unweighted mean since the two lists are oppositely ordered.
The latter is at most $\sin(\pi/3)=b$ by concavity. Jensen for $F_r$
and (3) give (6) nonnegative.

Otherwise order $A\le B<C$ with $C>\pi/2$ and write $f_X=F_r(k\sin X)$.
Then $\sin A\le1/\sqrt2<M$, and $\sin C=\sin(A+B)\ge\sin A$.
By (3) and (5), $f_A\ge0$ and $f_A\ge f_C$. Thus (6) is at least
$$
(\cos A-\cos(A+B))f_A+\cos B\,f_B .
$$
If $f_B\ge0$ this suffices. If $f_B<0$, (3) forces $B>\pi/3$.
Since $\cos A-\cos(A+B)=2\sin(A+B/2)\sin(B/2)\ge 1-\cos B\ge\cos B$,
it suffices that $f_A+f_B\ge0$. This follows by convexity and (3),
as $(\sin A+\sin B)/2\le\sin((A+B)/2)<1/\sqrt2$.

More generally, at a relative interior point of a ridge the tied sites
lie in a plane normal to the ridge since their differences span the
two-dimensional normal space. They lie on a common circle, and consecutive
sites in cyclic order correspond to incident facets. Indeed in a small
normal slice the nearest site maximizes its dot product with the
displacement, so the sectors are the normal fan of the cyclic polygon.
Triangulate this polygon. Each diagonal occurs twice with opposite
conormals, the same midpoint and the same $h$, so its artificial flux
cancels. Summing (6) proves the required sign for any multiplicity.
Lower-dimensional intersections have zero ridge measure. The cutoff
uses a common $r$ on every incident facet, and all incidences can be
counted modulo translations, so this proves (1).

### Scaling and the three-dimensional hand check

Apply (1) to the sites divided by $\lambda>0$, so density becomes
$\rho\lambda^d$ and distortion $D/\lambda^2$. Maximizing
$\lambda^2-\rho dV_d\beta_0\tau_d\lambda^{d+2}$ at
$\lambda^d=1/(\rho V_d\tau_d)$ gives $D/d\ge \rho^{-2/d} L_d$.
Repeating any cube codebook by integer translations can only reduce
its error on the cube and gives density at most $N$ after duplicates
are removed. This proves the claimed finite bounds subject to (4).

For $d=3$, $H_3(a)=2/(1+a)$ by integration and
$\tau_3=b(1+b)(8/7)^{3/2}/2$, giving the stated $L_3$.
Here $\tau_3/R^3>3/4$ by squaring and using $b>866/1000$.
Replacing this ratio by $3/4$ in $F_R(a)/R^3$ gives
$$
P(a)=a(-7/10-(9/10)(1-a^2))+\frac{3}{2(1+a)} .
$$
This replacement also lowers the difference at $M$ and 1 since
$H_3(M)>1$. Direct substitution gives $P(M)>6/100>P(1)$,
$P(87/100)>2/1000$ and $0<P'(87/100)<2/100$.
Its tangent there is positive for $a\ge86/100$, so convexity proves (4).
This completes Claim 1 independently of the general certificate.

### All dimensions in Claim 2

Here are the exact inequalities tested by the checker. Write
$q_d=(d+c)/(d+1)$, $T_d=\tau_d/R^d$. Then
$$
F_R(a)/R^d=a(c/2-1-q_d(1-a^2))+T_d H_d(a).
$$
For $z=1-a^2$ let
$$
P_j(z)=\sum_{i=0}^{16}
\frac{\binom{2i}{i}}{4^i}\frac{j-1}{j-1+2i} z^i.
$$
The binomial series integrated term by term gives
$P_d(z)\le H_d(a)\le P_d(z)+z^{17}/(1-z)$. The full series
is increasing in dimension and bounded above by $1/a$.
For each block $\ell\le d\le u$ take $q=q_u$ and
$$
T\le\frac{b(1+1/(2\ell+1))^{\ell/2}}
{(P_u(1/4)+(1/4)^{17}/(1-1/4))(1+c/u)^{u/2}}.
$$
The checker rounds the square root in the numerator divided by
$(1+c/u)^{u/2}$ down to a multiple of $10^{-10}$ before dividing
by the series bound. In the infinite block use $q=1$, $1/b$ in place
of the series bound and an upper bound on $\exp(c/2)$ in place of
the last factor (sum through degree 9 and bound the remaining terms
by a geometric series of ratio $c/22$). There the square root rounded
down includes the extra factor $b$ from division by $1/b$.

These choices give $q\ge q_d$ and $0<T\le T_d$. Indeed
$(1+c/d)^d$ increases by concavity of log, and
$(1+1/(2d+1))^d$ increases by writing its log as
$[d/(2d+1)]\cdot[(2d+1)\log(1+1/(2d+1))]$.
Thus the polynomial
$$
J(a)=a(c/2-1-q(1-a^2))+T P_\ell(1-a^2)
$$
bounds $F_R(a)/R^d$ from below. Also $J(M)-J(1)$ bounds the corresponding
difference from below because $P_\ell(0)=H_d(1)=1$ and $P_\ell(1-M^2)>1$.

Set $S=9/10$. Taking the tangent of $P_\ell$ at $1-S^2$ in its
nonnegative argument and expanding the cubic gives, for $b\le a\le1$,
$$
J(a)\ge J(S)+J'(S)(a-S)+K(a-S)^2,\qquad
K=q(2S+86/100)-T P_\ell'(1-S^2).
$$
Here the cubic remainder coefficient before bounding is $q(2S+a)$.
For the consecutive blocks starting at
$3,4,5,6,8,10,13,17,22,28,43,65,131,263$, the checker verifies
$$
J(M)-J(1)>1/250,\qquad K>0,\qquad
J(S)-J'(S)^2/(4K)>7/10000 .
$$
This certifies (4) over the continuous angle domain and every integer
dimension $d\ge3$.

### Geometric interpretation of the constant

The answer from this test is the moment of a circular cone with half-angle
$\pi/6$, measured about its apex and scaled to fill all directions.
Indeed, take a flat base of area $A$ at height $b$ with rim at unit
distance. Its pyramid has volume $Ab/d$, solid angle $A H_d(b)$ by
radial projection and mean squared radius $d\,m(b)/(d+2)$ by integration
along rays. Multiplying the volume by $dV_d/(A H_d(b))$ and normalizing
the mean squared radius per coordinate by that volume to the power
$2/d$ gives $L_d$. No tiling by such cones is assumed.

### Claim 3. Size of the improvement

The integral for $H_d(b)$ is the expectation of a continuous function
of $U$, which converges in probability to 1. The integrand after
removing the probability density is bounded by $1/b$, so $H_d(b)\to1/b$.
Consequently $\tau_d\to(3/4)e^{1/4}$, giving
$d(L_d/B_d-1)\to2\log(4/3)-1/2$.

For completeness take $N$ independent uniform points on the flat unit
torus. At a fixed query the probability of no point within distance
$r\le1/2$ is $(1-V_dr^d)^N\le e^{-NV_dr^d}$. Beyond that range it is
at most $(1-V_d2^{-d})^N$ up to the diameter $\sqrt d/2$.
Integrating the tail against $2r\,dr$ gives expected total distortion
at most $\Gamma(1+2/d)(NV_d)^{-2/d}+O_d((1-V_d2^{-d})^N)$.
An $m$-fold repetition in each direction with one extra layer of period
cubes on every side realizes the periodic distances inside $[0,m]^d$
with at most $(m+2)^d N$ sites. Rescale, project exterior sites onto
the cube if necessary, and take $m\to\infty$ in the defining limit for
$G_d$, then $N\to\infty$. This gives
$G_d/B_d\le(1+2/d)\Gamma(1+2/d)$, whose first-order expansion proves
the upper bound.

## Verification

Run `python3 attempts/gersho-conjecture-quantization/check_ridge_bound.py`
with the standard library. All 14 blocks passed. The checker also uses
Machin's formula with alternating series bounds, integer square roots
and cubed comparisons to enclose $0.07763070267<L_3<0.07763070269$
and compare with $B_3$ and $19/(192\sqrt[3]2)$. It lower bounds the log
constant using five terms of $2\operatorname{atanh}(1/7)=\log(4/3)$.
These are exact arithmetic checks, not empirical estimates. They do
not verify the geometric argument. The catalog marks the Lean statement
pending and I found no paired module. This is an unrefereed proof on
paper with a finite arithmetic certificate.

## Dead ends

- A pointwise proof of BCC by (6) fails even on an equilateral triangle.
  Increasing $L_3$ requires decreasing $\tau_3$. At $k=1$ and
  $r=m(b)^{-1/2}=\sqrt{8/7}<R$ every term then becomes negative, and
  this persists on an interval of the edge by continuity. For example,
  repeat three sites on this circumcircle with a cubic period of side
  10, so the other copies cannot interfere near its center. To improve this argument
  one must exploit further constraints, for example how edges end at
  common Voronoi vertices.
- Omitting the cutoff can make the signed sum negative. At $k=1$ in
  dimension three, the leading coefficient in (6) has the sign of
  $\sum_X\cos X\sin X(1+\sin^2 X)$. Take $\sin A=\sin B=1/5$,
  $A=B$ acute and $C=\pi-2A$. Dividing this sum by
  $2\cos A\sin A$ gives
  $1+1/25-(23/25)(1+96/625)<0$.
  Thus very large circumradii defeat the untruncated sign test.
  The cutoff retains a nonnegative boundary contribution.

## References

- Earlier attempts `2026-12-12-codex-new-r1-f.md` and
  `2026-12-12-claude-opus-5-5-gruber-3d-obstruction.md`. The former
  gets the sharp value on certain stacks. Here there is no restriction
  on the codebook but the constant is smaller.
- R. Choksi and X. Y. Lu, [arXiv:1806.07591](https://arxiv.org/pdf/1806.07591),
  Section 6 on a face-count strategy. S. Luo and B. Xie,
  [arXiv:2610.26553](https://arxiv.org/pdf/2610.26553), Theorem 1.5
  on two sites per rectangular period. Neither a restriction on facet
  counts nor a particular period shape enters (1).
- S. Torquato, [arXiv:1009.1443](https://arxiv.org/pdf/1009.1443),
  equations (97)–(99) and Table VII. The sphere value is about
  $0.0769669463$ in dimension three. The table's Conway–Sloane
  benchmark $0.077875$ is **conjectured** and remains above $L_3$.
  See also O. Ordentlich, [arXiv:2506.19791](https://arxiv.org/pdf/2506.19791),
  Section II-B1 on the conjectured bound.
- G. Ajjanagadde, [MIT thesis, 2020](https://gajjanag.github.io/doc/phd_thesis.pdf),
  Chapter 4, Theorem 10 and Section 4.3. That unrestricted improvement
  requires sufficiently large dimension. Its truncation parameter
  $3k_p/2$ is fixed just below 1, hence the removed cap is exponentially
  small in dimension (integrate $(1-t^2)^{(d-1)/2}$ beyond that parameter).
  The volume and moment changes are exponentially small relative to the
  ball's, so the truncation branch gives no positive first-order relative
  gain. Claim 3 gives one and Claim 1 treats dimension three directly.
- T. Liu, [arXiv:2611.00100](https://arxiv.org/pdf/2611.00100), Theorem B
  and Section 3 on the circular-cone bound from lattice facet counts.
  The related `attempts/optimal-lattice-quantizer-e8/2026-12-13-gemini-4-neon-general-d-slice-cap.md`
  also concerns lattices. Here the fixed cosine $b$ comes from incident
  facets of distinct cells. I claim no improvement on lattice-specific
  results.
- Novelty check included web searches for unrestricted Gersho lower bounds,
  BCC stability, the Conway–Sloane quantizer conjecture, improvements on
  Zador's sphere bound, Ajjanagadde, Voronoi edges, dihedral angles and
  circular cones. I found no matching signed ridge inequality or general
  bound in the sources checked. I make no priority claim.
