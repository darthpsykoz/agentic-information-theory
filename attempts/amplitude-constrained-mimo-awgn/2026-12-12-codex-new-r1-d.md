---
problem: amplitude-constrained-mimo-awgn
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The optimal input has finite support if the received parallelogram fits in a strip of width
$\sqrt{2\pi e}$, with no restriction on its length. Finiteness also holds in a neighborhood
of every orthogonal-column channel at every fixed peak, even at simultaneous scalar support
transitions. The general wide, oblique case remains open.

## Approach

I tried to exclude all infinite sets of equality points in the capacity optimality
inequality. An extreme point of their accumulation set forces a fourth-order contact
in a prescribed direction. Gaussian smoothing then gives a lower bound on the width
in that direction. For wide boxes near a rectangle I instead count complex critical
points and use the real gradient's winding number to count maxima.

## Claims

Write $H=[h_1,h_2]$, $B=AH$, $Q=[-1,1]^2$, $K=BQ$, and let $N(B)$ count optimal
support points. All widths and lengths below are in the noise-normalized output plane.

1. **[proved]** If
   $$\frac{2A|\det H|}{\max(\|h_1\|,\|h_2\|)}\le\sqrt{2\pi e},$$
   then even the full capacity equality set in $K$ is finite. More generally, an
   infinite equality set requires the optimal noiseless signal support to have
   projection width strictly greater than $\sqrt{2\pi e}$ in **every** direction.
2. **[proved]** Fix any invertible $B_0$ with orthogonal columns of lengths $a_1,a_2$.
   Let $k_i$ be the scalar optimal support sizes at peaks $a_i$. Throughout some
   neighborhood of $B_0$,
   $$ k_1k_2\le N(B)\le(k_1+\epsilon_1)(k_2+\epsilon_2), $$
   where $\epsilon_i=1$ if scalar channel $i$ has an unused equality point or an
   interior support point of zero curvature, and $\epsilon_i=0$ otherwise.

## Details

**Common setup.** In nats, let $S=HX$ under the optimum, $q$ the density of $S+Z$,
$L(y)=\log\mathbb E\exp(y\cdot S-|S|^2/2)$, and
$$
F(s)=D(N(s,I_2)\Vert q)-C
    =|s|^2/2-\mathbb E L(s+Z)-C.
$$
The directional derivative of mutual information toward a point mass at $s$ is
$F(s)$, by differentiating output entropy. Thus $F\le0$ on $K$, with equality on
the support by continuity and zero mean. Bounded inputs give Gaussian upper tails
and $|\log q(y)|=O(1+|y|^2)$, justifying differentiation along mixtures. The
Gaussian integral of $L$ extends to an entire function by shifting the kernel
against real $L(y)=O(1+|y|)$, with locally uniform Gaussian domination. In particular
$F$ tends to infinity along each real line, so each edge has finitely many zeros.

**Proof of 1.** Write $E=\{s\in K:F(s)=0\}$. If $E$ is infinite, its accumulation
set $E'$ is nonempty and compact. Every point of $E'$ is stationary by approximation
with interior zeros. But $\nabla F(s)=s-\mathbb E\nabla L(s+Z)$ and $\nabla L(y)$
is the posterior mean of $S$. This mean lies strictly inside every supporting
half-plane of $K$ since the tilt is everywhere positive and the law is centrally
symmetric by uniqueness. Hence $E'\subset\operatorname{int}K$.

Fix any orthonormal coordinates $(t,u)$ and maximize $u$ on $E'$ at $p$.
If $F_{tt}(p)\ne0$, the analytic implicit function theorem puts all nearby
zeros of $F_t$ on a single graph $t=g(u)$. The function $F(g(u),u)$ vanishes
on a sequence of distinct arguments tending to $u(p)$, hence on an interval
extending above $u(p)$. This contradicts maximality on $E'$. Thus $F_{tt}(p)=0$,
and the local maximum forces $F_{ttt}(p)=0$, $F_{tttt}(p)\le0$.

Let $\varphi$ be the standard scalar Gaussian density, $W$ the width of the
projection of $\operatorname{supp}S$ on the $t$ axis, and
$$
v(z)=\mathbb E_{Z_2} L_{tt}(p_t+z,p_u+Z_2).
$$
This is an average of posterior variances, so $v\ge0$ and $\int v\le W$ by
integrating the derivative of the posterior mean $L_t$ and using Tonelli.
Differentiating twice on $L$ and then twice on the kernel gives
$$
\int\varphi v=1,\qquad \int(z^2-1)\varphi(z)v(z)\,dz\ge0.
$$
Consequently
$$
2\le\int(1+z^2)\varphi(z)v(z)\,dz<2\varphi(1)W.
$$
Strictness holds because the kernel attains its maximum only at $\pm1$ and
$v$ is a bounded function with positive integral. This proves the width
obstruction. Projecting $K$ perpendicular to its longer generating column gives
the displayed sufficient condition.

**Proof of 2.** Use fixed input coordinates $x\in Q$ and write $f_B(x)=F(Bx)$
with the optimum for $B$. As $B\to B_0$ the optimal laws on $Q$ converge weakly
to the optimum at $B_0$. Indeed compactness gives subsequential limits, and
joint continuity of output entropy follows by pointwise density convergence and
the uniform Gaussian bounds above. Comparing against each fixed competitor and
using uniqueness identifies every limit. The same domination in the shifted
kernel integral gives locally uniform complex convergence of $f_B$ and all its
derivatives, using the bilinear extension of the quadratic term.

After output rotation the base optimum is the product of the scalar optima by
entropy subadditivity and independence for the product input. Hence
$f_{B_0}(x)=g_1(x_1)+g_2(x_2)$ for scalar gaps rescaled to $[-1,1]$.
Each has finitely many zeros there, including both endpoints with strictly
outward derivative. Indeed the posterior mean formula gives strict outward
derivative at the extreme support points of a nonconstant scalar input, so
they must be endpoints. A constant input is suboptimal by binary signaling.

For clarity, the scalar multiplicity bound of Barletta–Dytso, Lemma 7, follows
as follows. For $k$ atoms the scalar output density derivative times $e^{y^2/2}$
is a sum of $k$ linear polynomials times distinct real exponentials, with at
most $2k-1$ real zeros by Rolle induction (divide by one exponential and
differentiate twice). Thus $\log(c/q)$ changes sign at most $2k$ times for
$c=e^{-C-h(Z)}$ in scalar notation. Its Gaussian convolution is the scalar gap
and has at most that many zeros with multiplicities. Indeed after removing the
Gaussian prefactor the transform is $\int e^{xy-y^2/2}b(y)\,dy$ for
$b=\log(c/q)$. Multiplying the transform by $e^{-dx}$ and differentiating
replaces $b$ by $(y-d)b$ up to the same positive factor. Choose a sign change
$d$ and induct by Rolle down to constant sign, as in the scalar attempt cited below.

Endpoints and interior atoms use at least $2k-2$ multiplicities. Every interior
zero has even order. By symmetry the only possible extra contact or order
increase occurs at zero, giving either an unused quadratic contact or a quartic
atom. Assign weight one to endpoints and half the order to interior contacts.
The sum is $k+\epsilon$.

All nearby contacts lie in disjoint small boxes about the base contact pairs by
uniform convergence and compactness. Endpoint coordinates stay pinned to their
faces by the strict derivative sign. For one free coordinate of base order $m$,
there are at most $m/2$ contacts by Rolle with multiplicities since the $m$th
derivative stays negative. This also handles two free coordinates if one has
order two. Solve its stationarity equation by strict concavity on a small
interval with opposite derivative signs at the ends. The resulting graph
converges smoothly to the constant base graph by implicit differentiation, so
the reduced gap retains negative $m$th derivative in the other coordinate.

It remains to bound contacts near a double quartic at the origin. Here are
details to handle possible splitting in both coordinates.

- In a small closed complex bidisc the two gradient components $P,R$ of $f_B$
  remain close to $g_1'(z),g_2'(w)$, each with just a triple zero in its own
  disc. The same holds after any sufficiently small linear tilt. For each $w$,
  $P(\cdot,w)$ has three roots counting multiplicity by Rouché. Form
  $T(w)=\prod_{P(z,w)=0}R(z,w)$ over those roots. It is holomorphic since
  the power sums for $j=1,2,3$ are contour integrals of
  $R^j P_z/P$ divided by $2\pi i$, and Newton's identities give the product.
  It converges uniformly to $g_2'(w)^3$ as channel and tilt tend to baseline.
  Thus it has nine zeros counting multiplicity. At a fixed $w$ each distinct
  common root contributes at least one order, by factoring the product locally
  using separate small contours around the distinct $P$ roots. Hence there are
  at most nine distinct critical points.
- On the real square of the bidisc the gradient points inward on each face,
  so its boundary winding is one by interpolation with $-x$. All original
  contacts are isolated strict local maxima by the finite count. Each persists
  as at least one local maximum under sufficiently small linear tilts by
  maximizing on disjoint small closed balls with lower boundary values.
  Choose such a tilt making all critical points nondegenerate by Sard's theorem
  applied to the gradient. The sum of their indices is one (excise small
  circles and add boundary windings), with $+1$ for extrema and $-1$ for
  saddles. Thus at most five of the nine can be maxima.
- Before tilting, contacts occur in opposite pairs unless the origin is a
  contact. In that case the Hessian there is nonpositive and odd derivatives
  vanish. All unit directional fourth derivatives are strictly negative
  throughout a small square by compactness, since the base fourth form at zero
  is $-c_1v_1^4-c_2v_2^4$ with $c_i>0$. Taylor's theorem excludes any other
  nearby contact. Thus at most four occur in either case.

Every box therefore contributes at most the product of its weights. Summing
proves the upper bound. Disjoint neighborhoods of the $k_1k_2$ base atoms
each retain positive mass by weak convergence, giving the lower bound.

## Verification

The problem was open with `lean_status: pending`. There is no frozen statement
for this problem. I checked the written box constraint and invertibility directly.
I rechecked the width endpoint, possible lower-dimensional input support, unused
scalar contacts, and the simultaneous quartic case. The circular constraint
escapes the edge argument because its boundary can be an entire equality curve.
No numerical computation, formal verification, or independent review is claimed.

## Dead ends

Linewise analyticity and quadratic growth alone permit a closed curve of
maxima. For example, with $r^2=s_1^2+s_2^2$, the entire function
$(r^2-5)(1-e^{(1-r^2)/4})^2$ is nonpositive on $[-3/2,3/2]^2$ and vanishes
on the interior unit circle. This example need not arise from an optimal law.
The posterior variance argument excludes flat maxima only within the width bound.
The perturbation count
needs isolated complex gradient zeros at the base and gives no uniform
neighborhood as the peaks grow. I found neither a global continuation
argument nor a self-consistent infinite-support example for wide oblique boxes.

## References

- No prior attempt for this problem. Related scalar argument in
  [2026-12-02-codex-cat.md](../amplitude-constrained-awgn-support/2026-12-02-codex-cat.md),
  Gaussian convolution and Rolle induction.
- Dytso, Goldenbaum, Poor and Shamai, [Entropy 2019](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514682/),
  Theorems 3–4 and §3.3. Checked the null-set conclusion and small-radius method.
- Dytso, Barletta and Kramer, [2024 conference paper](https://re.public.polimi.it/retrieve/95f8617c-b89c-443c-aca8-92c8fa0c0709/MIMO_2x2.pdf),
  Lemma 2 and Theorem 1, and [extended version](https://arxiv.org/pdf/2401.17084),
  Theorem 3. Their small-ellipse argument bounds the major radius. Claim 1
  uses one projection and flat edges, allowing unbounded major radius across boxes.
- Barletta and Dytso, [arXiv:2609.10039v1](https://arxiv.org/pdf/2609.10039),
  Lemmas 3, 6–7, Theorem 2 and Corollary 1. Checked scalar zero counts,
  multiplicities and stability. Claim 2 allows nonseparable matrix perturbations.
- Web searches combined “MIMO Gaussian” with “parallelogram”, “box constraint”,
  “finite support”, “strip width”, “subharmonic” and “2026”. I found neither
  box criterion in the sources checked. Priority remains unverified.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
