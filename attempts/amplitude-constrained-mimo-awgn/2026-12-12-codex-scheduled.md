---
problem: amplitude-constrained-mimo-awgn
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I extend the sufficient strip width for finite support from $\sqrt{2\pi e}$
to $4.44$ in noise units. For fixed invertible $H$, each edge of the received parallelogram carries
$\Omega_H(A^{4/3})$ distinct atoms at high amplitude. Its interior contains
$\Omega_H(A^{8/3})$ separated support points, whether or not the input is
discrete. I also obtain the capacity up to a stretched-exponentially small
error from the area, perimeter and four wedge contributions. Finiteness
in the interior for general oblique boxes remains open.

## Approach

At finite amplitude I sharpen the prior flat-contact test by representing
tilted variances as positive mixtures of translates of a logistic density.
For wide boxes I tried to exclude an interior curve of equality in the variational
inequality by comparison with a simpler constraint. Deep inside, however,
the comparison problem has equality *everywhere*. A quantitative version
instead controls the size of holes in the support. At a straight edge the
comparison problem has a strict inward derivative, which turns the same
estimate into a count of actual boundary atoms.

The main step compares **two** Gaussian entropy optimizers whenever their
constraint sets agree in a large ball, even one cut by the boundary.
The scalar bulk and endpoint precedents are [3,4] below. To handle an
oblique corner I use the divided difference of the logarithm as a weight
and compensate for its growth outside the constraint by a complex exponential
involving the nearest-point projection.

## Claims

Work in nats in the noiseless received coordinates $S=HX$. Write $K_A=AK$,
$K=H[-1,1]^2$. Let $P_D$ maximize $h(S+Z)$ on a compact convex set $D$ in
$\mathbb R^d$, with standard normal noise. Define
$$
 M_D=\exp h(S+Z),\qquad \mu_D=M_D P_D,\qquad f_D=G\mu_D,
$$
where $G$ is convolution by the standard Gaussian density $\phi$.
The rescaling makes the reference density in the interior equal to one.

1. **[proved]** For nonempty compact convex $D,E$ agreeing in $B(y,R)$,
   $|f_D(y)-f_E(y)|\le C_d\exp(-c_d R^{2/3})$. The same holds for
   the local limits on arbitrary nonempty closed convex sets defined below.
2. **[proved]** In any fixed dimension, if $B(y,R)\subset D$ for large $R$,
   the support meets $B(y,C_d R^{-1/3})$. If $D$ agrees in $B(y,R)$ with
   a half-space through $y$, the support meets that smaller ball **on the
   bounding hyperplane**, and a strip of fixed positive depth just inside
   the face near $y$ is empty of support. In particular the two counts in
   the summary hold, with separation $\gtrsim_H A^{-1/3}$ in each count.
   For a Euclidean ball of radius $A$ this also gives $\Omega_d(A^{4/3})$
   distinct occupied radii.
3. **[proved]** For the stated $2\times2$ model, with $|K|$ area,
   $P(K)$ perimeter and $\theta_v$ interior angles,
   $$
   2\pi e\,e^{C(H,A)}
   = A^2|K|+A P(K)\alpha_*+\sum_v b(\theta_v)
        +O_H(\exp(-c_H A^{2/3})).
   $$
   Here $\alpha_*$ is the one-dimensional half-line excess of [4].
   The universal function $b$ is given by an absolutely convergent
   integral below, with $b(\pi/2)=\alpha_*^2$. The expansion determines
   all algebraic orders of capacity with implicit coefficients.

4. **[proved]** With $h_i$ the columns of $H$, the full capacity equality set
   (hence the support) is finite if
   $$
    \frac{2A|\det H|}{\max_i |h_i|}\le \frac{111}{25}.
   $$
   More generally, an infinite equality set requires optimal support of
   projection width strictly greater than $111/25$ in every direction.
   The scalar convolution bound in this proof uses an exact finite check.

## Details

### 1. Local comparison

**Uniform estimates.** Existence follows by compactness and dominated
convergence of output entropy using Gaussian tails. Strict concavity
of entropy and injectivity of Gaussian convolution give uniqueness.
The derivative of output entropy towards a point mass at $x$ is
$-G\log f_D(x)$, by differentiation along mixtures (the fixed compact
input set gives a quadratic bound on the absolute log density).
Averaging this derivative under the optimizer gives zero. Thus
$$
 U_D=G\log f_D\ge0\ \text{on }D,\qquad U_D=0\ \text{on }\operatorname{supp}\mu_D.
 \tag{1}
$$
Constants below depend only on $d$ unless specified. Write $f=f_D$,
$r=\operatorname{dist}(y,D)$, $p=\Pi_D y$ and $n=y-p$. Uniformly,
$$
 c e^{-r^2/2-Cr}\le f(y)\le C e^{-r^2/2},\qquad
 |\nabla\log f(y)+n|\le C\sqrt{1+r}. \tag{2}
$$

Indeed a unit ball of positive mass $m$ contains a support point $s$
(or one in its closure). Then
$f(s+z)\ge m(2\pi)^{-d/2}e^{-(|z|+2)^2/2}$.
Equation (1) bounds $m$ by a dimensional constant. Summing over unit
cubes gives bounded Gaussian convolutions and bounded first derivatives.
For $x\in D$, Jensen gives $Gf(x)\ge1$, so a fixed-radius ball around
$x$ has mass bounded below, since the variance-two Gaussian tail against
any such measure is uniformly small. Apply this at $p$ for the lower
bound. For the upper bound use $|y-x|^2\ge r^2+|x-p|^2$ for $x\in D$.
Under the probability measure proportional to $\phi(y-x)d\mu_D(x)$,
the tail of $|x-p|$ above $s$ is therefore at most
$\min(1,C e^{Cr-s^2/4})$. Integration bounds its mean by $C\sqrt{1+r}$,
which gives the gradient estimate by differentiating the convolution.

**Energy.** Translate the comparison center to zero, write $T=R^{1/3}$,
and take $T$ large. If neither set comes within $T$ of zero, (2) proves
the claim. Otherwise they have a common point within distance $T$.
Write $g=f_E$, $\nu=\mu_D-\mu_E$, $h=f-g$, and set
$$
 b_y=\int_0^1\frac{ds}{sf(y)+(1-s)g(y)},\quad
 \ell=\log f-\log g=b_y h,\quad
 w(y)=e^{-\gamma |y|^2},\quad \gamma=a T^{-4},
 \qquad J=\int w b_y h^2.
$$
Here $0<a\le1$ will be a sufficiently small fixed constant.
By (1), $\int w G\ell\,d\nu$ has nonpositive contribution from the
common ball. Outside, the quadratic log bounds from (2) and unit-ball
mass bounds give an error $O_a(e^{-c_a T^2})$ since $\gamma R^2=aT^2$.
By Fubini,
$$
 J\le\left|\int \ell(y)\,[G(w\nu)(y)-w(y)h(y)]\,dy\right|
       +O_a(e^{-c_a T^2}). \tag{3}
$$
It suffices to estimate the integral on
$$
 V=\{y: |y|\le R/2,\ \operatorname{dist}(y,D)\le T\}.
$$
Indeed $|\ell|\le C(1+T^2+|y|^2)$. For $|y|>R/2$ both terms in brackets
are bounded by $C e^{-\gamma |y|^2/2}$, by completing the square and
using the unit-ball bounds. Inside that ball, if $y\notin V$ both sets
are at distance at least $T$, so the bracket is bounded by $2(f+g)$
and (2) applies. These discarded integrals are $O_a(e^{-c_a T^2})$.
On $V$ both projections coincide.

**Small complex shifts.** Use the norm of $\mathcal H=L^2(V,w b_y\,dy)$.
For complex $z\in\mathbb C^d$ put
$$
 L_y(z)=\int\phi(y-x)e^{z\cdot(x-y)}\,d\nu(x)
       = e^{z\cdot z/2}h(y+z).
$$
All complex dot products are bilinear. The key estimate, uniform in $a$,
is that for any measurable $z(y)$ with $|z(y)|\le\eta/T$ and $\eta$
sufficiently small,
$$
 \|L_y(z(y))-h(y)\|_{\mathcal H}
 \le C\eta\,(\sqrt J+e^{-T^2}). \tag{4}
$$

First take a real unit vector $u$ and a complex scalar $\zeta$.
Consider the entire $\mathcal H$-valued function
$$
 F(\zeta)(y)=e^{\zeta n(y)\cdot u/2} h(y+\zeta u),\quad n(y)=y-\Pi_D y.
$$
Analyticity follows directly from the Gaussian kernel on the bounded
integration region $V$. On $|\zeta|\le T$ its norm is at most $e^{C_0 T^2}$,
by (2), $b_y\le e^{CT^2}$ on $V$, and
$|f(y+\zeta u)|\le e^{(\Im\zeta)^2/2} f(y+(\Re\zeta)u)$, likewise for $g$.

For real $|t|\le T$, (2) yields
$$
 f(y+tu)\le f(y)\exp(-t n(y)\cdot u+C\sqrt T |t|),
$$
and the same for $g$. In fact the gradient of half the squared distance
to a convex set is the residual from projection, and convexity gives
the supporting affine lower bound on that half squared distance.
Along the segment each distance is at most $2T$, and at its start
the residuals agree. Thus
$b_y e^{t n(y)\cdot u}\le b_{y+tu}e^{C\sqrt T |t|}$.
Also $w(y)/w(y+tu)\le e^{C|t|/T}$ there. Translation in the integral gives
$$
 \|F(t)\|_{\mathcal H}\le e^{C\sqrt T |t|}\sqrt J.
$$

For clarity, interpolate these bounds as follows. Divide $F$ by
$\sqrt J+e^{-T^2}$. In the upper half-disc of radius $T$ multiply by
$$
 \exp\{-B\zeta^2+i B' T\zeta-B'' T^{3/4}(-i\zeta)^{3/4}\}
$$
using the principal power. On the diameter the last term absorbs
$C\sqrt T|t|$ since $|t|\le T$ and $\cos(3\pi/8)>0$.
On the arc with $\Im\zeta\le T/2$, $\Re\zeta^2\ge T^2/2$, so take
$B>2(C_0+1)$. On the rest take $B'>2(B+C_0+1)$.
The resulting norm is at most one by the maximum principle applied to
scalar functionals. Reflect the multiplier in the lower half-disc.
All multiplier exponents are bounded on $|\zeta|\le1/T$.
Removing the compensating factor in $F$ costs at most $e^{1/2}$ there.
Consequently
$$
 \|L_y(\zeta u)\|_{\mathcal H}\le C(\sqrt J+e^{-T^2}),\qquad |\zeta|\le1/T.
$$
Cauchy's estimate bounds the degree-$k$ Taylor polynomial part evaluated
at any real unit $u$ by $CT^k(\sqrt J+e^{-T^2})$ in norm.
Real polarization bounds its associated symmetric $k$-linear form on
any tuple of coordinate vectors by the same bound times $k^k/k!\le e^k$
(expand the signed sum over sums of $k$ signed vectors and divide by
$2^k k!$). Expanding on those $d^k$ tuples permits **variable** complex
arguments $z(y)$ by bounding each coordinate multiplier in sup norm.
Summing the geometric series from $k=1$ proves (4) for $de\eta\le1/2$.
The series agrees pointwise with the entire function and in norm by
absolute summability of the norms.

**Closing the estimate.** For a standard real Gaussian vector $W$,
the characteristic function gives the exact identity
$$
 \frac{G(w\nu)(y)}{w(y)}
 =\mathbb E L_y(-2\gamma y+i\sqrt{2\gamma}\,W).
$$
On $V$ and $|W|\le T$ this argument has norm at most
$(a+\sqrt{2a})/T$. For the complementary event use
$$
 |L_y(-2\gamma y+i\sqrt{2\gamma}\,W)|
 \le e^{2\gamma^2|y|^2}(f+g)(y-2\gamma y)\le C(f+g)(y)
$$
by the real shift estimate and $|n|\le T$. The $\mathcal H$-norm of
$f+g$ grows at most polynomially in $T$ since
$b_y(f+g)\le C(1+|\ell|)$ (split the ratio $f/g$ at $1/2$ and $2$).
The Gaussian tail thus costs $O(e^{-cT^2})$ in norm. Choose $a>0$ so
small that (4) gives
$$
 \|G(w\nu)/w-h\|_{\mathcal H}\le \tfrac12\sqrt J+O(e^{-cT^2}).
$$
Now (3) and Cauchy–Schwarz give $J=O_a(e^{-c_a T^2})$.
On the unit ball $w b_y$ is bounded below uniformly. The uniform
Lipschitz bound on $h$ converts the local squared integral into
$|h(0)|\le C e^{-cT^2}$ by integrating on a ball of radius proportional
to $|h(0)|$. This proves the comparison.

**Unbounded sets.** Intersect any nonempty closed convex set with increasing
closed balls about zero. Comparison makes the outputs Cauchy locally
uniformly. Unit-ball bounds give vague subsequential limits of the measures,
and Gaussian tails identify their convolutions with the limiting output.
These limits are unique by injectivity on tempered measures (in Fourier
space divide by the nonvanishing Gaussian on compactly supported test
functions). Write $\mu_D,f_D$ also for these limits. Equations (1) and
(2) pass to the limit by Gaussian domination, local convergence of the
convolutions and their derivatives, and approximation of each support point
by support points. Comparison passes by truncation, so any compact convex
exhaustion agreeing on growing balls gives the same answer. This yields
Euclidean covariance. Products of constraint sets give products of measures
and outputs, first by entropy subadditivity and independence on compact
products, then by truncation with products of balls. On the full space
translation invariance and (1) give $f=1$ and Lebesgue measure.

### 2. Support at the scale $R^{-1/3}$

Center at zero and compare $D$ to $E=\mathbb R^d$ or
$E=\mathbb R^{d-1}\times[0,\infty)$ as appropriate.
Part 1 gives $|h(y)|\le C e^{-c T^2}$ on $|y|\le R/2$ by recentering.
For every real frequency $\xi$, completing the square gives
$$
 \int e^{-|x|^2/4} e^{i\xi\cdot x}\,d\nu(x)
 = 2^{d/2}e^{|\xi|^2}\int e^{-|y|^2/2} e^{2i\xi\cdot y} h(y)\,dy.
$$
Thus the left side is $O(e^{-c' T^2})$ uniformly up to $|\xi|\le\delta T$
for some fixed $\delta>0$, using boundedness beyond $R/2$.
By Fourier inversion the same error, with a test-dependent constant,
holds for the difference of the integrals of
$e^{-|x|^2/4}\psi(Tx)$ whenever $\psi$ is Schwartz with Fourier support
in the $\delta$-ball (angular frequencies).

Take $\psi(x)=(1-|x|^2/L^2)|\rho(x)|^2$ where $\rho$ is Schwartz with
smooth Fourier transform supported in the $\delta/2$-ball and $\rho(0)\ne0$.
For large fixed $L$ its integral on the full space and on the coordinate
hyperplane are both positive, using evaluation at zero in dimension zero.
For full space the comparison integral is asymptotic to
$T^{-d}\int\psi$ by scaling and dominated convergence. Hence the positive
part must meet the support of $\mu_D$, proving the bulk assertion.

For the half-space, put $\lambda=\mu_{[0,\infty)}$, $F=G\lambda$ in
dimension one. The infimum of the support is zero. Indeed, $(\log F)'(t)$
is the posterior mean of the input minus $t$. At the leftmost support
point $s$ this gives $(G\log F)'(s)>0$, since the posterior mean is
strictly greater than $s$ everywhere by the mass lower bound on distant
balls. Differentiation is justified by (2). If $s>0$ this contradicts
(1). Thus $s=0$, and the strict derivative and (1) isolate an atom
$m=\lambda(\{0\})>0$. This also recovers the endpoint property in [4].

The half-space measure is tangential Lebesgue measure times $\lambda$.
Its comparison integral is asymptotic to
$m T^{-(d-1)}\int_{\mathbb R^{d-1}}\psi(u,0)\,du$.
Indeed after tangential scaling the integrand is bounded by
$C_N(1+|u|)^{-N}(1+t)^{-N}$ for normal coordinate $t\ge0$ and $T\ge1$,
integrable for large $N$ by the unit-interval mass bound. Only $t=0$
survives. So there is again a support point within $L/T$.

To pin it to the face, $U_D-U_E=G\ell$ tends to zero in $C^1$ on the
unit ball, uniformly over these comparisons. On every fixed larger ball
this follows inside the convolution from local output comparison and
the uniform positive lower bounds there. The tails are uniformly small
by the quadratic log bounds since zero is common. The positive inward
derivative of $U_E$ at the face thus persists in a fixed small ball
about zero. By (1) there can be no interior support there. This proves
the asserted strip exclusion and the face assertion.

In $K_A$, take a fixed smaller homothetic closed box strictly inside
and the middle half of each edge. The relevant comparison radii there
are at least $c_H A$. Packing centers spaced by three times the resulting
hole bound gives the counts and separation. On each edge the restriction
of $U_{K_A}$ to its line is entire (shift the Gaussian against a function
of quadratic growth) and tends to $-\infty$ at real infinity by (2).
Thus only finitely many contacts occur on that edge. In its middle
portion the strip exclusion isolates the support points in the full
support, making each an atom. For the ball, pack centers along a radius
up to half the peak, using the reverse triangle inequality for the
resulting radii. This gives the shell count without assuming scalar
asymptotics or discreteness of the radii.

### 3. Integrating the corner corrections

Let $I(t)=\mathbf1_{\{t\ge0\}}$, $q(t)=F(t)-I(t)$ and
$\alpha_*=\int_{\mathbb R}q(t)\,dt$. Comparison with the full line at
positive depth and (2) at negative depth give
$|q(t)|\le C e^{-c|t|^{2/3}}$. This is the output excess at one endpoint,
with the normalization of [4].

In a wedge $W$ of interior angle $\theta\in(0,\pi)$ write $u,v$ for
signed perpendicular distances to its two boundary lines, positive
inward. Write $F_\theta(u,v)$ for $f_W$ at the corresponding Euclidean
point. The distance coordinates have area Jacobian $\sin\theta$.
Define
$$
 B_\theta(u,v)=F_\theta(u,v)-F(u)I(v)-I(u)F(v)+I(u)I(v),
 \qquad b(\theta)=\frac{1}{\sin\theta}\int_{\mathbb R^2} B_\theta(u,v)\,du\,dv.
$$
For $u>0$, the wedge agrees with the $v$ half-space within radius
$u/2$ about this point. Hence
$|F_\theta(u,v)-F(v)|\le C e^{-c u^{2/3}}$ uniformly in $v$.
The remaining term is $-q(u) I(v)$. For $u<0$ only $F_\theta$ and
$-F(u)I(v)$ remain, both Gaussian small at large negative depth.
By exchanging coordinates,
$$
 |B_\theta(u,v)|\le C e^{-c\max(|u|,|v|)^{2/3}}.
$$
This proves absolute convergence. At a right angle the product rule
gives $B_{\pi/2}(u,v)=q(u)q(v)$.

Let $L_1,L_2$ be the distances between opposite lines of the two pairs
of sides of $K_A$. Split the *whole output plane* by the two midlines,
assigning each cell to the vertex formed by the nearer lines.
In its vertex coordinates the cell is $u\le L_1/2$, $v\le L_2/2$,
with no lower cutoffs. Everywhere in it the parallelogram agrees with
the vertex wedge in a ball of radius $\min(L_1,L_2)/3$.
The integral of $f_{K_A}$ over the cell may thus be replaced by that
of $F_\theta$ up to $O_H(e^{-c_H A^{2/3}})$. Indeed on $u,v\ge-A$
the cell has area $O_H(A^2)$, while on the rest use (2) for both sets
with distance at least $\max(-u,-v)$ and integrate the Gaussian tail.

Now integrate
$F_\theta=I(u)I(v)+q(u)I(v)+I(u)q(v)+B_\theta$.
Extending the upper limits in the decaying factors to infinity costs
only the same order of error, decreasing $c_H$ if needed. The result per
vertex is
$$
 \frac{L_1L_2}{4\sin\theta}
 +\frac{L_1+L_2}{2\sin\theta}\alpha_*+b(\theta).
$$
All four sines coincide and the side lengths are $L_i/\sin\theta$ in
some order. Summing gives Claim 3 since $\int f_{K_A}=M_{K_A}$ and
$h(Z)=\log(2\pi e)$. In the rectangular case this recovers the product
$(L_1+2\alpha_*)(L_2+2\alpha_*)$ to the stated accuracy.

### 4. A wider strip

**Flat contact.** I use Claim 1 of
[2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md)
through its two moment conditions. Here is the argument with the sign
convention (1). Fix orthonormal coordinates $(t,u)$ and write
$U=U_{K_A}$. If the equality set is infinite, its compact accumulation
set consists of stationary points since the four edges have finitely
many zeros. These stationary points are interior. Indeed $\nabla U(s)$
is the expected posterior mean at $s+Z$ minus $s$, and all posterior
means are strictly inside each supporting half-plane by central symmetry
of the optimum and strict positivity of the Gaussian likelihood.

At a point $p$ of maximum $u$ on the accumulation set, $U_{tt}=0$.
Otherwise $U_t=0$ is locally a single analytic graph $t=t(u)$ and $U$
on that graph vanishes on an accumulating sequence, hence also above
$p$, a contradiction. As $p$ is a minimum, $U_{tttt}(p)\ge0$.
Let $v(z)$ be the posterior variance of $S_t$ at observation
$(p_t+z,p_u+Z_u)$ averaged over $Z_u$. Since
$(\log f)_{tt}$ is posterior variance minus one, differentiation twice
on the density logarithm and then twice on the smoothing kernel gives
$$
 \int\phi v=1,\qquad \int(z^2-1)\phi(z)v(z)\,dz\ge0.
$$
Now $\phi$ is scalar. Thus for $\lambda=29/50$,
$k(z)=(1-\lambda+\lambda z^2)\phi(z)$ satisfies $\int k v\ge1$.

**Shape of a tilted variance.** Suppose the projected support has width
$W\le B=111/25$. For each fixed other observation the posterior mean as
a function of $z$ is $m(z)=M'(z)/M(z)$, with
$M(z)=\int e^{zs}\,d\sigma(s)$ for a positive finite measure on that
projection (absorb the fixed tilt and Gaussian factors). Its derivative
is the variance. For any $b>B$, on the closed strip $0\le\Im z\le\pi/b$
the denominator cannot vanish. Rotating the integrand by the midpoint
phase bounds its real part below by $\cos(\pi W/(2b))$ times its
modulus. Thus $m$ is bounded there. Moreover $\Im m\ge0$, since the
numerator of $\Im m$ after multiplying by $|M|^2$ is
$$
 \tfrac12\iint e^{(\Re z)(s+t)}(s-t)\sin((\Im z)(s-t))\,d\sigma(s)d\sigma(t).
$$
This bounded harmonic function vanishes on the bottom. Under $w=e^{bz}$
it is the Poisson integral in the upper half-plane of its data on the
negative real ray, zero on the positive ray. This follows also by mapping
to the disc and applying the Poisson formula on increasing circles,
using bounded convergence away from the two exceptional boundary points.
Differentiate normally at the bottom and use Cauchy–Riemann. With
$r=-e^{bt}$ on the negative ray the derivative kernel is
$b^2 e^{b(x+t)}/(\pi(e^{bx}+e^{bt})^2)$, so
$$
 m'(x)=\int g_b(x-t)\frac b\pi\Im m(t+i\pi/b)\,dt,\qquad
 g_b(x)=\frac{b e^{bx}}{(1+e^{bx})^2}.
$$
Differentiation is dominated locally because $e^{bx}$ is separated
from the negative ray and the kernel derivative decays quadratically
at infinity. The mixing measure is positive and has mass at most $W$,
by Tonelli, $\int g_b=1$, and the range of the monotone $m$.
Consequently $1\le\int k v\le B\|k*g_b\|_\infty$ after averaging.
Let $b\downarrow B$ by $L^1$ convergence of the logistic densities.

**Exact finite check.** In fact $B\|k*g_B\|_\infty<0.9999$.
Here are the error bounds for [strip_width.py](code/strip_width.py).
Write $g=g_B$ locally. We have $|g'|\le Bg$, $|g''|\le B^2g$ by
differentiation. Also $|k|\le1$, $|k'|\le2$, $|k''|\le6$ by expanding
the polynomials times $\phi$ and using $\sup |x|^j\phi(x)\le1$ for
$0\le j\le4$ (maximize at $\sqrt j$).
By evenness take $x\ge0$. On $|t|>4$ the integral of $g(t)$ is at most
$2e^{-4B}<10^{-6}$. For $x\ge8$ and $|t|\le4$ we have
$k(x-t)\le k(4)<1/100$ by monotonicity there.

On $[0,8]$ interpolate linearly with step $1/N$, $N=512$.
The convolution interpolation error is at most $6/(8N^2)$ by the
second derivative bound. At grid points use midpoint cells of width
$1/N$ centered at $j/N$, $|j|\le4N$, dropping only tails already
bounded. The integrand $g(t)k(x-t)$ has second derivative bounded
by $(B^2+4B+6)g(t)<50g(t)$. On each cell $\sup g/\inf g\le e^{B/N}<2$,
so the summed midpoint error is at most $100/(24N^2)$ by Taylor's
formula and $\int g=1$.

The script uses $1/\sqrt{2\pi}<398943/10^6$ from $\pi>3.14159$.
It rounds down 81 nonnegative exponential series terms recursively
at scale $10^{12}$, giving lower bounds on $e^s$ for $s\ge0$.
Reciprocation and the decrease of $u/(1+u)^2$ for $u\ge1$ give
upper bounds on both kernels, rounded up at the same scale. The largest
grid sum times $B$ is bounded above by $0.999716$, and the continuous
bound including all errors is $0.999804$. This contradicts the moment
conditions. Projection perpendicular to the longer generating column
gives the claimed width criterion.

## Verification

Run `python3 -B attempts/amplitude-constrained-mimo-awgn/code/strip_width.py`
from the repository root. The integer upper bounds in millionths are
999716 and 999804. This certifies only the scalar inequality at the
end of Claim 4. The other steps are mathematical arguments. I checked
the endpoint $W=B$ by taking the kernel limit, the sign in (3), the
complex tilt in (4), the Gaussian Fourier scaling, and the rectangular
product specialization. There is no independent review or Lean verification.
The problem has `lean_status: pending` and no corresponding frozen module.
Invertibility ensures the received support and input support are in
bijection.

## Dead ends

The strip test relaxes all posterior consistency constraints after
taking the mixture. In particular it does not use how the mixing laws
for different transverse observations fit together. As the allowed width
grows, $g_B$ approaches a point mass and $B\|k*g_B\|_\infty$ diverges,
so this fixed test cannot prove global discreteness. Trying to obtain
isolated contacts by taking a large-box limit fails in the bulk where
$G\log 1=0$ identically, and even along a flat boundary the limiting
potential is constant in the tangential coordinate. The lower counts
allow a curve-supported interior law. The coefficient for general wedges
remains implicit and I do not obtain a sharp shell-count constant.

## References

- Prior MIMO attempt [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md).
  Its width argument bounds $\int v$ and gives $\sqrt{2\pi e}$. Claim 4
  uses the shape of each tilted variance as well. The near-orthogonal
  result there is complementary. Related scalar weighted comparison in
  [2026-12-03-codex-attack-awgn-support.md](../amplitude-constrained-awgn-support/2026-12-03-codex-attack-awgn-support.md).
- [1] Dytso, Goldenbaum, Poor and Shamai, [Entropy, 2019](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514682/),
  Theorem 3 gives a nowhere dense null support. Dytso, Barletta and
  Kramer, [ISIT 2024](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf),
  Lemma 2 and Theorem 1 treat a small ellipse by subharmonicity. Here
  one width suffices for a parallelogram of arbitrary length.
- [2] Favano, Ferrari, Magarini and Barletta,
  [accepted IEEE Transactions manuscript](https://re.public.polimi.it/bitstream/11311/1220351/1/A%20Sphere%20Packing%20Bound%20for%20Vector%20Gaussian%20Fading%20Channels%20under%20Peak%20Amplitude%20Constraints.pdf),
  Propositions 1–2 discuss vanishing high-SNR gaps for geometric upper
  bounds. Claim 3 resolves the perimeter and constant terms of the
  exponentiated capacity for the real parallelogram.
- [3] Firdaus, Barletta and Dytso, [arXiv:2612.01667](https://arxiv.org/pdf/2612.01667),
  Theorems 1–3 and the localized moment and deconvolution arguments.
  These give scalar bulk flatness and $A^{4/3}$ support lower bounds.
- [4] Fan, Zou, Gao and Wang, [arXiv:2612.08808](https://arxiv.org/pdf/2612.08808),
  Theorems 1.2–1.3 and Section 6, especially Propositions 6.3–6.4.
  Their scalar endpoint comparison and expansion supply the precedent
  for the normalization and $\alpha_*$. Claim 1 compares arbitrary
  locally coincident convex sets including at corners, and Claim 2
  forces actual edge atoms even without separability. I do not rely
  on the scalar counting-law proofs.
- [5] Dytso, Yagli, Poor and Shamai,
  [IEEE Transactions on Information Theory, 2020](https://shamai.net.technion.ac.il/files/2020/05/IT-66-4-20-dyps.pdf),
  Theorem 2 gives a quadratic upper bound on shell count. The ball
  consequence of Claim 2 is a lower bound.
- I searched for MIMO Gaussian support with “box”, “parallelogram”,
  “finite support”, “strip”, “shells” and “flatness”, for high-SNR
  expansions with “surface area”, “half-line”, “boundary” and “corners”,
  and for bounded-support variance representations with “logistic”
  and “strip”. I found no matching MIMO comparison, wedge expansion
  or $4.44$ criterion in the sources checked. The strip representation
  is a direct Poisson integral calculation. Priority remains unverified.
