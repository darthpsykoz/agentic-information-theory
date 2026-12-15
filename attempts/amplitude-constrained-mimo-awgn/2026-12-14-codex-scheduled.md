---
problem: amplitude-constrained-mimo-awgn
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I claim that the maximizing input has finite support for **every**
invertible real two-by-two channel with a per-antenna peak constraint.
The proof uses the central symmetry and straight sides of the received
parallelogram. It gives no effective bound on the number of points.
This is an unrefereed mathematical argument. The catalog has
`lean_status: pending` and there is no paired frozen Lean statement.

## Approach

I build on the polygon and contour deformation in
[2026-12-12-gemini.md](2026-12-12-gemini.md). The obstruction there
was a possible transcendental curve of stationary points, with cancellations
among contributions from several poles of an edge transform.

I work with the **gradient**. Its leading contribution from each edge
points along the edge and is an explicit exponential sum times a Gaussian.
Even if the sum cancels at one point, it cannot stay small on every circle
around that point. A complex curve trapped inside such a circle in the
tangential coordinate must follow a path in the normal coordinate to
arbitrarily large distance. There the normal equation becomes impossible.
When two edges tie, their tangents are independent, and the possible
directions of cancellation are too sparse to carry a limit of complex curves.

## Claims

1. **[proved]** Let a compactly supported probability measure in the
   plane have a two-dimensional centrally symmetric polygon as convex
   hull of its support. Suppose each edge meets the support in finitely
   many points, each isolated in the support. With the posterior mean $m$ in (1) below,
   the holomorphic equation $s=G(s)$, where $G$ is the Gaussian smoothing
   of $m$, has a discrete solution set in $\mathbb C^2$.
2. **[proved]** For any centrally symmetric compact convex polygon
   with interior in the plane, the Gaussian capacity equality set is
   finite. In particular the unique optimal input on $[-A,A]^2$ has
   finite support for every invertible $H$ and $A>0$.

## Details

### Reduction of Claim 2 to Claim 1

Use the noiseless received signal $S=HX$ and the polygon $K=H[-A,A]^2$,
or translate a centrally symmetric polygon so its center is zero.
Use nats, standard Gaussian noise $Z$, and the bilinear dot product
on complex vectors. Write $|s|$ for the Hermitian norm, $Q(s)=s\cdot s$.
For a law $P$ of $S$ put
$$
 M(z)=\int e^{z\cdot x-|x|^2/2}\,dP(x),\quad
 m(z)=\frac{\nabla M(z)}{M(z)},\quad
 G(s)=\frac1{2\pi}\int_{\mathbb R^2} e^{-Q(y-s)/2}m(y)\,dy. \tag{1}
$$
On the real plane $m$ is the posterior mean given $S+Z=y$. It is bounded,
so $G$ is entire by Gaussian domination on compact sets.

For the optimum, the capacity gap at $s$ is
$$
 F(s)=D(N(s,I)\Vert P_{S+Z})-C
      = |s|^2/2-\mathbb E\log M(s+Z)-C,\qquad
 \nabla F(s)=s-G(s)
$$
for real $s$. Compactness gives existence by continuity of output entropy
(Gaussian tails and a uniform quadratic bound on the absolute log density).
Strict concavity and Gaussian injectivity give uniqueness, hence symmetry.
Differentiating entropy toward a point mass gives $F(s)\le0$ on $K$,
with the same domination. Its average is zero, so it vanishes throughout
the support. Since $\log M(y)=O(1+|y|)$ on the real plane, shifting the
Gaussian kernel extends $F$ to an entire function, growing to $+\infty$
along every real line at either end. Thus each edge of $K$ has only
finitely many equality points.

Let $P_0$ be the convex hull of the support. Every real stationary point
is in its relative interior, since every posterior gives positive weight
to the complement of any proper supporting face. All interior equality
points of $K$ are stationary. If $\dim P_0<2$ the line argument already
suffices. Otherwise every support point on $\partial P_0$ lies on
$\partial K$, and is isolated even in the equality set, since accumulation
would imply stationarity by continuity. All extreme points of $P_0$
belong to the compact support. Hence $P_0$ is a centrally symmetric
polygon meeting the hypotheses of Claim 1. This recovers the geometric reduction
in Claim 1 of the Gemini attempt. Discreteness in Claim 1 below gives
finitely many stationary points in compact $K$. Invertibility transfers
finiteness back to the input.

### Proof of Claim 1. Geometry of the convolution

Suppose the analytic set $\{s=G(s)\}$ contains a closed complex curve
$X$ of pure dimension one. This follows if the set is not discrete,
by taking its nonisolated points. Indeed at least one scalar equation
is nontrivial since $G$ is bounded on real inputs. At any zero its
local zero set consists of finitely many parametrized holomorphic
branches through that point (Weierstrass preparation and Puiseux).
On each parametrizing disc the other equation either vanishes
identically or has only the central zero after shrinking. Thus the
nonisolated locus is closed and through each of its points there is
a nonconstant holomorphic disc in that locus, even at singularities.
In particular $X$ is unbounded by the maximum principle applied to
$|s|^2$.

Write $s=a+ib$, $R=|s|$. Choose an edge, with outward unit normal $n$
and unit tangent $\tau$ of either sign. Put
$$
 p=s\cdot n,\quad t=s\cdot\tau,\quad
 E(t)=-\tfrac12\Re(t^2),\qquad E_0=-\tfrac12\Re Q(s).
$$
Opposite edges give the same $E$. We index these exponents by
**unoriented** edge directions, using central symmetry. Set $h=\max n\cdot x$
on the support. Define the finite exponential polynomial
$$
 D(w)=\sum_{n\cdot x=h} P(\{x\})e^{w\tau\cdot x-|x|^2/2}
$$
over its edge atoms. In particular the two endpoints have positive
mass. The rest of the support has $n\cdot x\le h-\delta$ for a common
$\delta>0$, by isolation and compactness. For any fixed $L$, uniformly
for $\Re z_1=r\ge0$ and $|\Re w|\le L$,
$$
 e^{-h z_1} M(z_1 n+w\tau)=D(w)+O_L(e^{-\delta r}). \tag{2}
$$
The same error estimate holds after either first derivative. All zeros
of $D$ lie in a fixed vertical strip by extreme-term dominance. There
is an upper half-plane zero. Otherwise conjugation and positivity on
the real axis would make $D$ zero-free, so by Hadamard factorization
for exponential type it would be a single exponential, impossible by
the two different real growth slopes.

Here are the contour bounds used below. Details are included to specify
uniformity when $p$ is arbitrarily large compared with $t$.
Use real coordinates $y=rn+u\tau$ in each outward half-strip
$r\ge r_0,\ |u|\le L$. We can choose $L$ and then $r_0$ sufficiently
large that the half-strips are disjoint. Outside a fixed compact
region use the contour
$$
 y\longmapsto y+i\Phi(y),\qquad
 \Phi(y)=
 \begin{cases}
 (\Im p)n+\chi(u)(\Im t)\tau &\text{in an edge half-strip},\\
 b &\text{elsewhere}.
 \end{cases} \tag{3}
$$
Here $\chi$ is smooth, zero on $|u|\le L/2$, one near $|u|\ge L$,
and takes values in $[0,1]$. In a central ball use zero shift and
interpolate to (3) by a smooth radial multiplier between zero and one.
Start the interpolation beyond all the strip bases, so (3) has no
seam there. Enlarge the fixed lower limit of each strip to $r_1$
so the entire strip above that limit uses (3).

Indeed in the cone exposing vertex $v$, if both scalar products of
$y$ with the unit directions from the adjacent vertices toward $v$
are at least $L/2$, then $y\cdot(v-x)\ge (L/2)|v-x|$ throughout the
polygon, by nonnegative linear combination. Isolation makes the term
at $v$ dominate the sum of absolute values of all the others by a
factor of two for large $L$, regardless of imaginary part. Away from a
fixed ball this covers the complement of the strip cores $|u|<L/2$
by the finite normal fan, including the ramps. Increase $L$ also to
put every zero of each $D$ in $|\Re w|<L/2$. In the cores the shift
is normal, so (2) and positivity of $D$ on the compact real interval
apply. Thus throughout the homotopy multiplying $\Phi$ by $[0,1]$,
$M$ is nonzero and $m$ uniformly bounded. Stokes' theorem for each
component of the holomorphic two-form in (1) permits (3), with the
Jacobian $\det(I+i\,d\Phi)$. The lateral boundary at infinity vanishes
by Gaussian decay for each fixed $s$.

Where the shift is identically $b$ the integrand is bounded by
$C e^{-|y-a|^2/2}$, giving $O(1)$ after integration. The fixed central region
contributes at most
$$
 O((1+R)^2 e^{E_0+O(R)}), \tag{4}
$$
since $|b-\Phi|\le |b|$. In each half-strip $r\ge r_1$ the integral is
$$
 \frac1{2\pi}\int_{r_1}^\infty e^{-(r-\Re p)^2/2}
 \int_{\gamma} e^{-(w-t)^2/2}m((r+i\Im p)n+w\tau)\,dw\,dr, \tag{5}
$$
where $\gamma:u\mapsto u+i\chi(u)\Im t$, $-L\le u\le L$.
Consequently its absolute value is at most
$$
 C(1+|t|)\exp\{E(t)+L|\Re t|-\tfrac12(\Re p)_-^2\}, \tag{6}
$$
where $x_-=\max(0,-x)$. For $\Re p\le0$ the exponent before the
linear term is at most $E_0$. Bounded pieces left by the cutoffs are
included in (4).

### The gradient contribution from one edge

Suppose $\Re p\ge cR$ for a fixed $c>0$, $|t|\to\infty$, and orient
$\tau$ so that $\Im t\ge |t|/2$. Fix a sufficiently high ceiling $H_0$
missing all zeros of $D$. For the distinct zeros $w_j$ with
$0<\Im w_j<H_0$ and their multiplicities $d_j$ put
$$
 B(t)=\sum_j d_j e^{-(w_j-t)^2/2},\qquad
 A(t)=\max_j |e^{-(w_j-t)^2/2}|.
$$
Choose the ceiling to include at least one fixed zero. In particular
$A(t)\ge e^{E(t)-C_1|t|-C_1}$ with $C_1$ independent of any further
increase of $H_0$. I claim that (5) equals
$$
 i\sqrt{2\pi}\,\tau B(t)+o(A(t)). \tag{7}
$$
The little-oh is uniform as $|t|\to\infty$ under the stated bounds.

To see this, discard $r<\Re p/2$ using the Gaussian tail in (5), at
cost $O((1+|t|)e^{E(t)+L|\Re t|-c'R^2})$. For larger $r$, straighten
the two ramps into vertical walls at $\pm L$ and a real bottom,
by vertex dominance in the ramp bands. Move the bottom to height
$H_0$. On the ceiling $m$ stays bounded by (2), and on the remaining
walls by dominance. These paths have total length $O(1+|t|)$ and
the real Gaussian exponent is bounded by
$$
 E(t)+L|\Re t|-H_0\Im t+H_0^2/2
$$
because $H_0\le\Im w\le\Im t$. Choose $H_0/2>L+C_1+1$.
This makes the new paths negligible relative to $A(t)$.

In the swept rectangle excise circles $|w-w_j|=1/|t|$.
Outside their interiors $|D|\ge c_1 |t|^{-d_{\max}}$ for large $|t|$
by local factorization and compactness. By (2) no poles are missed,
and on the circles
$$
 m((r+i\Im p)n+w\tau)
   = h n+\tau D'(w)/D(w)+O((1+|t|)^{2d_{\max}}e^{-\delta r}).
$$
The Gaussian modulus there is at most a constant times $A(t)$.
The positively oriented circle integrals of the main term are exactly
$2\pi i\,\tau d_j e^{-(w_j-t)^2/2}$, even for multiple zeros.
This comparison avoids labeling any split poles. Integration in $r$
gives (7), since the retained normal Gaussian integral tends to
$\sqrt{2\pi}$ and $|B|\le(\sum d_j)A$.

Two consequences will be useful.

- If $t/R\to T\ne0$, cancellation $|B(t)|/A(t)\to0$ requires
  $\Re((w_j-w_k)T)=0$ for some $j\ne k$. Otherwise the largest
  $\Re(w_j T)$ is unique and all other terms are exponentially smaller.
- For any sequence $t_\ell$ there is a subsequence and a fixed
  $\rho\in(1,2)$ on which
  $|B(t_\ell+v)|\ge c_2 A(t_\ell+v)$ **for all** $|v|=\rho$.
  Indeed divide the individual terms at $t_\ell$ by $A(t_\ell)$,
  omitting $d_j$, and take a convergent subsequence of their vectors.
  Some limiting entry has modulus one. After removing the common
  factor $e^{-t_\ell v-v^2/2}$ the translated normalized sum converges
  uniformly on $|v|\le2$ to a nonzero exponential polynomial in $v$
  with distinct exponents $w_j$ (Vandermonde). Choose a circle missing
  its zeros. The corresponding normalized maximum is uniformly bounded
  above there.

### Limits of directions and a unique leading edge

Let $Y$ consist of all nonzero limits $s_\ell/R_\ell$ with $s_\ell\in X$
and positive real $R_\ell\to\infty$. It is closed off zero by a diagonal
argument, conical under positive dilations and nonempty. In discussing a
direction $z\in Y$ we can take $|z|=1$ and $R_\ell=|s_\ell|$. Write
$E_j(z)=E(z\cdot\tau_j)$ for each edge direction and $E_0(z)=-\Re Q(z)/2$.

Suppose first $\Re Q(z)>0$. If all $E_j(z)<0$, (4) and (6) give
$G(s_\ell)=O(1)$, impossible. Suppose now the maximum over the edge
directions is nonnegative and **unique**. Use its frame and put
$P=z\cdot n$, $T=z\cdot\tau$. Since
$\Re(P^2)=\Re Q(z)+2E(T)>0$, choose the opposite edge if necessary
so $\Re P>0$. Write $p_\ell=s_\ell\cdot n$, $t_\ell=s_\ell\cdot\tau$.
We must have $|t_\ell|\to\infty$. If it stayed bounded on a subsequence,
all other directions would have strictly negative exponent and (6)
would give a bounded contribution even from this edge. Also
$|\Im t_\ell|/|t_\ell|$ has lower limit at least $1/\sqrt2$.
For $T\ne0$ this follows from $E(T)\ge0$. For $T=0$ a subsequence
violating it by a fixed margin would have $E(t_\ell)\le-c|t_\ell|^2$
and again (6) would suffice. Orient the tangent on a subsequence so
$\Im t_\ell>0$.

Here we use that $X$ is a curve. We construct a ray
$$
 p=p_\ell+(1+i\beta)u,\quad u\ge0,\qquad t=t_\ell+v,\quad |v|\le2,
 \tag{8}
$$
with $|\beta|<1$, along which this edge remains separated from every
competitor. More precisely, with $N=R_\ell+u$ there is $\eta>0$ such that
for all large $\ell$ throughout (8)
$$
 \Re p\ge\eta N,\qquad \Re(p^2)\ge\eta N^2,\qquad
 E(t)-E_j(pn+t\tau)\ge\eta N^2
 \quad\text{for every other direction }j. \tag{9}
$$
For a competing tangent $d n+f\tau$, $d^2+f^2=1$, $d\ne0$, twice
the last difference is
$$
 d^2\Re(p^2-t^2)+2df\Re(pt).
$$
At $u=0$ the margins are strict at scale $R_\ell^2$. Choose initially
$\beta=\Re T/\Im T$ if $T\ne0$, and zero otherwise. Then $|\beta|\le1$
and $\Re((1+i\beta)T)=0$. The limiting linear coefficient in $u$,
after division by $R_\ell$, is
$2d^2(\Re P-\beta\Im P)>0$ since $\Re P>|\Im P|$.
The same works for $\Re(p^2)$ with $d=1,f=0$ in the linear coefficient.
If necessary perturb $\beta$ slightly inside $(-1,1)$, preserving
all strict linear inequalities. The quadratic coefficients are now
strictly positive. These bounds persist uniformly for bounded $v$,
proving (9).

Since $|pn+t\tau|\asymp N$, (4), (6), (7) and (9) give uniformly on (8)
$$
 G(pn+t\tau)=O(1)+i\sqrt{2\pi}\,\tau B(t)+o(A(t)). \tag{10}
$$
Indeed $E_0=E(t)-\Re(p^2)/2$. The opposite edge is suppressed
by (6), and the margins in (9) absorb every linear error.
In particular the discarded terms from (4) and the other strips,
divided by $A(t)$, are bounded by $C e^{-cN^2}$ for large $\ell$. Here
$|t|\to\infty$ uniformly with $\ell$ and $\Im t\ge |t|/2$.
At a solution the normal equation implies
$\eta N\le O(1)+o(A(t))$, hence $N/A(t)\to0$ uniformly over solutions.
The tangential equation then requires $|B(t)|/A(t)\to0$.
Use the circle consequence of (7) on a subsequence. For large $\ell$
there is **no** solution on $|v|=\rho$ for any $u\ge0$.

Fix one such $\ell$. The set of $u\ge0$ with a point of $X$ in (8)
at $|v|<\rho$ contains zero and is relatively closed by compactness of
the closed disk and absence of points on its rim. It is relatively open
by the open mapping theorem on a local branch projected to $p$.
A branch with constant $p$ would give a whole complex line of solutions
by the identity theorem in $t$, contradicting the empty rim.
Thus the set is the whole ray. This is impossible as $u\to\infty$
with $\ell$ fixed. In fact (10) is bounded on that ray for this fixed
tangential disk, while $\Re p\to\infty$. This excludes every unique
nonnegative maximum in $\Re Q>0$.

### Ties and the maximum principle

We use the following elementary property of $Y$. On any compact
neighborhood away from zero a real part of a holomorphic function
defined nearby cannot have a value on $Y$ in the interior strictly
above all its values on $Y$ on the boundary (including an empty
boundary intersection). Indeed take a sequence of rescalings of $X$
approaching that interior point. By compactness the boundary gap
persists, since every subsequential boundary limit belongs to $Y$.
This violates the maximum principle on the rescaled curves. For
precision one can add a sufficiently small positive multiple of
$|s|^2$ in the rescaled variables. A maximum then occurs at an
interior point and restriction to any local nonconstant holomorphic
parametrization contradicts the submean inequality, strictly so for
the squared norm by its power series average.

In $\Re Q(z)>0$, the quadratic form on real unit tangents
$\tau\mapsto -\Re((z\cdot\tau)^2)/2$ takes any nonnegative value in at
most two unoriented directions. Indeed it is a constant plus a second
harmonic of the angle, and its average is $-\Re Q(z)/4<0$. Thus
any remaining maximum ties exactly two directions. Use their frames $(n_j,\tau_j)$,
$j=1,2$, and independent complex coordinates $T_j=z\cdot\tau_j$.

If the tie is at zero, both $\Re(T_j^2)=0$, so these points lie in
a finite union of products of two real lines in the complex coordinates.
For a positive tie, choose outward normals with $\Re(z\cdot n_j)>0$
as above, and signs with $\Im T_j>0$. Both terms have the expansion
(7), with their own sums and maxima $B_j,A_j$ evaluated at
$t_j=s_\ell\cdot\tau_j$. The other terms are negligible relative to
$\max(A_1,A_2)$ by the strict quadratic separation, and this maximum
grows exponentially in $R_\ell^2$. Thus the equation implies
$$
 \tau_1 B_1+\tau_2 B_2=o(\max(A_1,A_2)).
$$
The tangents are linearly independent even over $\mathbb C$. On a
subsequence one $A_j$ realizes the maximum and $B_j/A_j\to0$.
The first consequence of (7) therefore places $z$ in one of the sets
$$
 \Re((w_k-w_l)T_j)=0,\qquad \Re(T_1^2-T_2^2)=0,\qquad w_k\ne w_l.
$$
Only finitely many choices are needed, using one fixed ceiling for
each oriented frame. The two holomorphic functions inside the real
parts are local complex coordinates since the other $T$ is nonzero.

These alternatives are incompatible with the maximum principle for
$Y$. Indeed, if positive ties occur, in the relatively open region
where $\Re Q>0$ and $\max E_j>0$ the set $Y$ is covered by finitely
many relatively closed sets of the indicated type (include the
condition that the indicated pair maximizes). Some member contains
a nonempty relatively open piece of $Y$, since a finite union of closed
sets of empty interior has empty interior. In local holomorphic
coordinates this piece is contained in a real plane, after rotations
of coordinates. Center at a point of the piece. The real part of
$-z_1^2-z_2^2$ in these centered coordinates has a strict peak there
on that plane, a contradiction on a small closed ball. With positive
ties excluded, the same argument in $\Re Q>0$ applies to the finite
union of real planes for zero ties. We conclude
$$
 Y\subseteq \{\Re Q\le0\}. \tag{11}
$$

### The boundary of the cone

Suppose $z\in Y$ with $Q(z)=i b_0$ for real $b_0$. I show the whole
connected component through $z$ of
$\{Q=i b_0\}\setminus\{0\}$ lies in $Y$. Locally take holomorphic
coordinates $(w,v)$ with $v=Q-i b_0$, possible since $z\ne0$.
The slice $Y\cap\{v=0\}$ must be relatively open in the leaf.
Otherwise near a relative boundary point take a missing $w_0$ as
close as desired and a nearest slice point $w_*$ in the chart
(minimize in a closed subdisk, choosing $w_0$ close enough that
$w_*$ is interior). Then
$$
 \Re\frac{w_*-w_0}{w-w_0}
$$
is at most one on the slice locally and equals one only at $w_*$.
In a small closed coordinate ball about $(w_*,0)$ avoiding the pole
and with $|v|<1/2$, the function $\Re(v+v^2)$ is strictly negative
on $Y$ off the slice by (11), and zero on it. Adding a sufficiently
large positive multiple of this function makes the boundary values
on $Y$ strictly below one by compactness, contradicting the same
maximum principle. This proves openness, and relative closedness
then proves the component assertion.

In coordinates $z_1+i z_2,z_1-i z_2$, $Q$ is the product.
For $b_0\ne0$ the leaf is connected and approaches both complex null
lines at infinity. By dilating down and taking limits, $Y$ then contains
both punctured null lines (let one product coordinate be $r e^{i\theta}$
and the other $i b_0/(r e^{i\theta})$, then divide by $r$).
For $b_0=0$ it contains at least one such line.

Neither line is possible. In any edge frame its points have the form
$z=\lambda(n\pm i\tau)$. Take $\lambda=e^{i\theta}$. At $\theta=0$
this edge direction has
exponent $1/2$, strictly larger than every other direction and than
$E_0=0$. This persists for small $\theta$, with $\Re(z\cdot n)>0$.
Orient the tangent to give positive imaginary projection. Choose
$\theta$ in this interval avoiding the finitely many equalities
$\Re((w_j-w_k)(z\cdot\tau))=0$ for distinct poles in (7). Along a
sequence realizing this direction, (4), (6) and (7) now give a single
exponentially large tangential term with $|B|/A$ bounded below.
This contradicts $G(s_\ell)=s_\ell$. Thus (11) is strict everywhere
on $Y$.

Finally compactness on the unit sphere gives $\Re Q(s)\le-c|s|^2$
on $X$ outside a ball for some $c>0$, since any violating sequence
with ratio tending to zero or above would yield a forbidden direction.
Hence $\Re Q$ attains a maximum on $X$ with a strict gap to the boundary
of a sufficiently large ball. This contradicts the maximum principle
on $X$ itself, as above. This proves Claim 1 and completes the argument.

## Verification

I rechecked the projection argument for $T=0$, the case of a zero
maximum shared by two directions, and both components of the punctured
null cone. The argument needs isolation **in the support** at every
edge atom to make (2) uniform in both imaginary parts. No symmetry of
the weights is used in Claim 1. The opposite edges of the hull are
used to choose the favorable normal when $\Re(P^2)>0$.

**Numerical cross-check only.** From the repository root run
`python3 -B attempts/amplitude-constrained-mimo-awgn/code/box_residues.py`
with mpmath 1.3.0. The [script](code/box_residues.py) compares the
real-line Gaussian integral of both components of $m$ at fixed normal
coordinate $r$ with the shifted line plus residues. It uses
$$
 M(z,w)\propto \cosh z\cosh(w-a)\cosh(w+a)+1/2.
$$
This is a genuine finite input after expanding and multiplying each
positive coefficient at $x$ by $e^{|x|^2/2}$ and normalizing.
The edge poles are $\pm a+i(k+1/2)\pi$. For the full transform at $z=r$
replace $a$ by $\tfrac12\operatorname{arcosh}(\cosh(2a)+1/\cosh r)$.
Thus even a double zero of the edge denominator at $a=0$
splits into two simple zeros. The test takes $r=12,24$,
$\Im t=\pi/2+6$ and $(a,\Re t)=(0,0),(\pi/4,0),(\pi/4,1/5)$.
The two line integrals are truncated at real parts $\pm20$ and
evaluated at 65 decimal digits.

The largest observed absolute contour residual was below $2\cdot10^{-56}$.
For the poles crossed by this finite shift, the largest componentwise
error from replacing the exact residue contributions by the tangential
edge approximation, divided by $\sqrt{2\pi}A(t)$, dropped from
$2.28\cdot10^{-4}$ or less at $r=12$ to below $1.4\cdot10^{-9}$ at
$r=24$. At $(\pi/4,0)$ the leading pair cancels and $|B|/A$ was
about $1.13\cdot10^{-6}$ including the next pair. These are floating-point
checks of the inner contour calculation only. They do not certify
quadrature error, the ray argument or the theorem. There has been
no independent review or Lean verification.

## Dead ends

I first tried to exclude stationary points one at a time in the
region $\Re Q>0$. With several zeros of the edge polynomial on one
exposed line the residue sum has no general lower bound proportional
to its largest term. Even the two lowest terms of the example above
can cancel exactly. A limit of directions also loses information when
$t=o(R)$, where the errors from (2) can be amplified by the tangential
Gaussian. This is why (8) keeps a disk of **fixed** radius in the
unscaled tangential variable and (9) controls the infinite ray at once.

A separate attempt to use $Q$ as a proper projection fails if one
only knows (11). An unbounded sequence with $Q(s)=O(1)$ could still
approach a null line. The local maximum argument on the boundary
of (11) forces a whole punctured null line, where one can choose the
phase freely. The argument does not address arbitrary curved boundaries
or dimensions above two.

## References

- [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md),
  strip and near-orthogonality criteria, and
  [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md),
  width $4.44$ and high-amplitude estimates. Neither width nor an
  angle restriction is imposed here.
- [2026-12-12-gemini.md](2026-12-12-gemini.md), Claim 1, the normal
  fan deformation and the edge argument in Claim 3. I use that geometry
  and replace the logarithmic branch cuts by gradient residues. The
  earlier algebraic-curve conclusion is not needed. The ray argument
  and the maximum principle for limits address its first dead end.
- A. Dytso, M. Goldenbaum, H. V. Poor and S. Shamai (Shitz),
  [Entropy 21, 200 (2019)](https://www.mdpi.com/1099-4300/21/2/200),
  §3, especially Theorem 3 and Remark 4. Their general result gives
  nowhere dense support of measure zero. Claim 2 gives finiteness
  in the centrally symmetric planar polygon case.
- A. Dytso, L. Barletta and G. Kramer,
  [ISIT 2024, pp. 2365–2370](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf),
  Theorem 3 and §III-B. The conference theorem concerns small ellipses
  with unequal radii. Circular symmetry permits continuous support,
  and the straight-edge reduction here does not apply to ellipses.
- I searched the web and arXiv listings for Gaussian MIMO capacity
  with “per antenna”, “box”, “polygon”, “parallelogram”, “polytope”,
  “finite support”, “analytic curves” and “2026”. I found no matching
  general polygon finiteness proof in the sources checked. Priority
  and correctness remain subject to review.
