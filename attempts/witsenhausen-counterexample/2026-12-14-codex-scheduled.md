---
problem: witsenhausen-counterexample
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every **fixed** $\sigma>1/2$ I get a sharp equivalent, including the
constant, for the gain of the optimal scalar controller over the best affine
pair as $k\downarrow0$. It comes from two rare Gaussian tails. I locate the
first jump on each side and its height to additive $o(1/\sqrt{\log(1/k)})$.
This gives the second term asked about at the end of Zhu's transport
preprint, even when that term comes entirely from linear control.

I also prove an $O(d^2)$ error bound for the exact residue method proposed
in the previous attempts. I do not get the exact policy or cost at a fixed
nonlinear pair, or improve the certified benchmark number.

## Approach

Write $X=X_0$, $f(X)=X+U_1$ and $g(Y)=U_2$. My direct attempt was to recover
the optimum by solving chains with the starting state's residue revealed.
The error can be controlled, but the full chain still needs a global
optimization. Instead I use a property of the **unrelaxed** optimum. At
moderate inputs its chosen signals must all be estimated very accurately by
one decoder. Gaussian testing forces them into very narrow groups separated
by wide gaps. An affine comparison on the central group then controls the
decoder's false alarms to much higher precision than a bound by total cost.
This determines the first significant gap. At that gap the soft binary
Bayes risk, including its prefactor, matters.

## Claims

1. **[proved]** Let $G_d$ be the optimal cost with $X\bmod d$ available to
   both controllers (full infinite chain, no edge relaxation). For fixed
   positive $k,\sigma$, $0\le J^*-G_d=O_{k,\sigma}(d^2)$ as $d\downarrow0$.
   Also $G_{d/2}\ge G_d$. This settles Claim 7 of
   `2026-12-13-claude-opus-5-5-cluster-chain.md`.
2. **[proved]** Write $\epsilon=k^2$, $s=\sqrt{2\log(1/\epsilon)}$ and fix
   $\sigma>1/2$. Use natural logs. Define
$$
r=\frac1{4\sigma^2},\quad h=\frac{1-r}{2},\quad j=\frac{1+r}{2},
 \quad c=1/h.
$$

$$
\lambda=rc,\quad a=rc^2,\quad A=\log\sqrt{2\pi r},\quad B=\frac{\sqrt{\pi/2}}{\sin(\pi h)}.
$$
Set
$$
P_0=\epsilon^a(cs)^{-1-(1+c)\lambda}e^{-(1+\lambda)A},
\quad H=\frac{1}{j\lambda}.
$$

$$
w_*=c,\quad
v_*=jw_*+\frac1h\log(Bhj).
$$
Then with $J_{\rm aff}$ the minimum over affine pairs,
$$
\boxed{J_{\rm aff}-J^*\sim 2\epsilon P_0 H e^{-\lambda v_*}}.
$$
In particular $\sigma^2-J^*/\epsilon\sim 2P_0 H e^{-\lambda v_*}$
if $\sigma>(1+\sqrt2)/2$, and is asymptotic to $\sigma^2\epsilon$
if $1/2<\sigma\le(1+\sqrt2)/2$. At equality the negative power of $s$
decides which term wins.
3. **[proved]** Put
$$
m(v)=cs+\frac{(1+c)\log(cs)+A+v}{s},\qquad
D(v,w)=m(v)-w/m(v).
$$
The strategy sending the best affine signal for $|X|\le m(v_*)/2$
and $\operatorname{sgn}(X)D(v_*,w_*)$ outside, with a Bayes decoder,
achieves the equivalent in Claim 2. Moreover every optimum, up to null
sets, leaves its central group on each side at absolute input
$m(v_*)/2+o(1/s)$ and jumps by $D(v_*,w_*)+o(1/s)$. Here “central
group” means the maximal interval about zero with $|f(x)|<1$.
On that interval the essential range has diameter $O(ks)$.
In its interior the signal is continuously differentiable with uniform
slope $\epsilon(1+o(1))$. The number of jumps farther out remains open.

## Details

### Claim 1. A uniform quadrature argument

Write $\rho$ for the density of $X$. For a fixed decoder and signal $u$
the loss at input $x$ is
$$
L(x,u)=k^2(x-u)^2+R(u),\qquad R(u)=E[(u-g(u+Z))^2].
$$
Disintegrating over $b\in[0,d)$ gives unnormalized weights $d\rho(x_i)$
on $x_i=b+id$, averaged with $db/d$. Consider any finite-cost genie
policy at a residue, with weighted cost $V$. We show $V\ge J^*-O(d^2)$
uniformly. We may take $V\le k^2\sigma^2+1$, since zero signaling is
available in the original problem. For small $d$ the weight inside $[-1,1]$
is uniformly bounded below. Hence some signal used there has bounded
magnitude and bounded $R$. At every node we can switch to this one if
cheaper. The resulting signals satisfy $L(x_i,u_i)\le C(1+x_i^2)$,
$|u_i|\le C(1+|x_i|)$, with constants independent of the residue and policy.

In the original problem send $u_i$ throughout the length-$d$ cell centered
at $x_i$ and use this residue's decoder. On that cell the second derivative
of $\rho(x)L(x,u_i)$ is bounded by $C'(1+|x_i|^6)e^{-x_i^2/(4\sigma^2)}$
for $d\le1$, by the product rule. The midpoint error summed over cells
is $O(d^2)$ since the mesh-weighted sum of this envelope is uniformly
bounded (split into unit intervals). Thus $J^*\le V+O(d^2)$. Average
and infimize. The reverse inequality and dyadic monotonicity follow by
discarding information, since the remainder modulo $d/2$ is a
function of the remainder modulo $d$.

### Claims 2 and 3. The central group

Henceforth constants can depend on fixed $\sigma$ and a large fixed
$M>c+4$. Use $\phi,Q$ for standard normal density and upper
tail. By Wu–Verdú (Theorems 1–2) we may take an optimal nondecreasing
$f$ and a Bayes decoder. Equivalently monotonicity follows by increasing
rearrangement, with equality only for the monotone coupling since the
source is atomless and the cost strictly quadratic. Translating both
signal and decoder shows $E f=0$.

Take an affine minimizer $f_0(x)=\alpha x$, $g_0(y)=\beta y$. Centering
and Gaussian regression give
$$
J_{\rm aff}=\min_\alpha\{\epsilon\sigma^2(1-\alpha)^2+
\alpha^2\sigma^2/(1+\alpha^2\sigma^2)\},\quad
\beta=\alpha^2\sigma^2/(1+\alpha^2\sigma^2).
$$
Every minimizing slope tends to zero by comparison with $\alpha=0$,
so stationarity gives $\epsilon(1-\alpha)=(1-\beta)^2\alpha$,
$\alpha=\epsilon+O(\epsilon^2)$ and $\beta=O(\epsilon^2)$.
For decoder $g_0$ the exact conditional cost at any signal $u$ is
$$
L_0(x)+[\epsilon+(1-\beta)^2](u-\alpha x)^2,\qquad
L_0(x)=\epsilon(1-\alpha)x^2+\beta^2.
$$
In particular $\sigma^2-J_{\rm aff}/\epsilon\sim\sigma^2\epsilon$.

**Separation.** As $J^*\le\epsilon\sigma^2$, some signal $u_0$ used
at $|x|\le1$ has $|u_0|=O(1)$ and $R(u_0)=O(\epsilon)$. Optimality
against switching to this single signal gives almost everywhere
$$
(f(x)-x)^2+R(f(x))/\epsilon\le(u_0-x)^2+O(1).
\tag{1}
$$
Thus $|f(x)|\le 2|x|+O(1)$ globally. Among $|x|\le Ms$ all risks
are $O(\epsilon s^2)$. For any two such signals (also allowing $u_0$)
at distance $l$, their summed risks are at least $l^2 Q(l/2)$ by
integrating the lesser Gaussian density times the sum of squared errors.
For $l\le1$ this forces $l=O(ks)$, and for $l>1$ Mills' bounds force
$l\ge 2s-O(\log s/s)$. Thus distance at most one is an equivalence
relation here. The number of groups is bounded independently of $k$.

Let $C$ be the group of $u_0$ on this window, $P=\Pr(C^c)$, and
$U=\{|X|>Ms\}$. By (1) all other groups require $|x|\ge s-O(1)$
(expand the squares). Thus $P$ is exponentially small in $s^2$.
By $E f=0$, (1) and Gaussian tail integration,
$|E[f\mid C]|=O(sP)$, since $\Pr(U)\le P$. Consequently on $C$
we have $|f|=O(ks+sP)$, including $u_0$ (choose it from the good set).
For each other group let $d$ be the absolute value of a representative.
Every member has the same sign and magnitude $d+O(ks)$. Using (1)
again gives
$$
\operatorname{sgn}(f)x\ge d/2-O(1/s).
\tag{2}
$$
All estimates ignore null sets. Monotonicity makes the groups intervals
in input order.

In fact the central interval has no internal jumps in its continuous
representative. To see this, $g(y)=E[f\mid f+Z=y]$ is uniformly
$O(1+|y|)$. Its denominator is at least
$\Pr(C)\phi(|y|+1)$, and the posterior contribution of $|f|>2|y|+2$
to the absolute mean is bounded by $E|f|/\Pr(C)$ by comparing kernels.
Since $u_0\to0$ and $R(u_0)\to0$, $g$ tends to zero in local $L^2$.
Differentiating the Gaussian convolution for $R$ twice therefore gives
$R''(u)=2+o(1)$ uniformly for $|u|\le1$ (uniform Gaussian domination
of the differentiated tails). Continuity allows the pointwise comparison
with all constant signals simultaneously by using rationals first.
Thus in $C$ the signal satisfies $2\epsilon(f-x)+R'(f)=0$.
Strict convexity there and implicit differentiation give
$f'(x)=\epsilon(1+o(1))$ uniformly in the interior, extending across
any null set by the unique inverse. In particular the exits are the
first jumps.

**Keeping the affine baseline.** Let $p_C(y)$ be the unnormalized
output density on $C$, and $g_C$ its conditional Bayes estimate.
The cost contributed by $C$ using $g_C$ is at least
$$
E[1_C L_0(X)]-O(\epsilon^2 P+\epsilon s^2 P^2).
\tag{3}
$$
The factor $P$ here is essential for small $\sigma$. To prove this,
subtract $E[f\mid C]$ from the signal there, calling the result $F$.
Conditional MMSE is unchanged, and the original control cost is at least
the centered one minus $\epsilon\Pr(C)E[X\mid C]^2=O(\epsilon s^2P^2)$
by completing the square. Now $|F|=O(ks)$ on $C$ and its unnormalized
output density $q$ satisfies $q(y)\ge\Pr(C)\phi(y)e^{-O(k^2s^2)}$
by Jensen. Write $\Delta=F-\alpha X$ on $C$. The saving from replacing
$\beta y$ by the conditional Bayes decoder for $F$ is exactly
$$
\int \frac{(E[1_C K_F(y)])^2}{q(y)}\,dy,\qquad
K_t(y)=(t-\beta y)\phi(y-t).
$$
Use the norm in $L^2(dy/\phi(y))$. In this norm
$\|\partial_t K_t-\phi\|=O(|t|+\beta)$ for $|t|\le1$ by
differentiation (a polynomial times $e^{|y|}\phi(y)$ dominates the
first two derivatives). Also $E K_{\alpha X}=0$ by full Gaussian
regression and $E\|K_{\alpha X}\|^2=O(\epsilon^2)$,
since $\|K_t\|^2=e^{t^2}[(1-2\beta)^2t^2+\beta^2]$.
Consequently
$$
\|E[1_C K_F]\|
\le O(\epsilon\sqrt P)+|E[1_C\Delta]|+
O(ks+\beta)\sqrt{E[1_C\Delta^2]}.
$$
Here the first term bounds the omitted $C^c$ by Cauchy–Schwarz,
and the middle term is at most $\alpha\sigma\sqrt P$ by centering.
The resulting saving is $O(\epsilon^2P)+o(1)E[1_C\Delta^2]$,
absorbed as in (3) by the exact quadratic penalty for decoder $g_0$.

**Testing at the first gap.** The central excess for the actual decoder is
$$
T=\int p_C(y)(g(y)-g_C(y))^2\,dy=O(\epsilon s^2P)
$$
by (3), $J^*\le J_{\rm aff}$, nonnegativity off $C$, and
$E[1_{C^c} L_0]=O(\epsilon s^2P)$. Suppose there is a noncentral
group in the window, and let $d_0$ be the least representative magnitude.
By (2),
$$
P\le O(1)\exp(-r d_0^2/2),
$$
including the exterior $U$, since (2) implies $d_0\le2Ms+O(1/s)$.
For the event $|g(Y)|>d_0/2$ the miss probability under the corresponding
representative is $O(\epsilon)$ by (1), while the false alarm probability
under some central signal is $O(\epsilon P)$ by $T$ and
$|g_C|\le O(ks+sP)$. For two unit Gaussians at distance $l$, false
alarm $b$ and miss $e$ satisfy $l\ge Q^{-1}(b)+Q^{-1}(e)$, by thresholding
the likelihood ratio. Since $Q^{-1}(K e^{-z^2/2})=z+O(\log z/z)$
for fixed $K>0$, we obtain
$$
d_0\ge s+\sqrt{s^2+r d_0^2}-O(\log s/s),
\qquad d_0\ge cs-O(\log s/s).
\tag{4}
$$
The last step uses $c=1+\sqrt{1+rc^2}$ and the derivative of
$x-\sqrt{s^2+r x^2}$ being at least $1-\sqrt r>0$.
In particular $P\le P_0 s^{O(1)}$, also true if there is no other
group. Thus the error in (3) is $o(\epsilon P_0)$.

### The binary calculation and the matching bounds

For an individual noncentral group of probability $p$ and magnitude $d$,
put $p=Q(\sqrt r\,m)$, so the upper source tail of the same probability
starts at $m/2$. Discard groups with $p<P_0/s^4$, as well as $U$.
Their total potential gain is at most their affine cost, $o(\epsilon P_0)$
by bounded group count and the choice of $M$. For each retained group,
(2), (4) and the Gaussian tail bounds give
$$
cs-O(\log s/s)\le d\le m+O(1/s),\qquad
m\le cs+O(\log s/s).
$$
There is at most one such group per sign by separation. Write
$m=m(v)$, $d=D(v,w)$, so $v,w=O(\log s)$ in absolute value.

Reflect to the positive sign for the calculation. Among sets of mass
$p$ the upper tail maximizes the input mean. Its mean by Mills'
expansion is $m/2+2\sigma^2/m+O(m^{-3})$. Comparing the affine cost
with just the control cost on this group gives an upper bound on the
saving of
$$
\epsilon p\{d(m-d)+4\sigma^2 d/m+o(1)\}
=\epsilon p\{w+1/r+o(1)\}.
\tag{5}
$$
Indeed $d(m-d)=w-w^2/m^2$ and replacing a signal by its group
representative changes the expression inside braces by $O(ks^2)$.
For an actual upper tail sent to the constant $d$, (5) holds with
equality to the indicated precision, using the second tail moment
$O(s^2)$.

**Price of confusion.** Define the binary risk
$$
I(p,d)=d^2\int_{\mathbb R}
\frac{\phi(y)p\phi(y-d)}{\phi(y)+p\phi(y-d)}\,dy.
$$
After (3) is charged, the estimation costs left are at least
$(1-o(1))\sum I(p,d)$ over retained groups. Indeed, at each $y$ keep
the central excess $p_C(g-g_C)^2$ and the losses to the conditional
group means weighted by their output densities. Dropping within-group
variances can only reduce cost. The central mean lies between the two
outer means, so the adjacent-pair projection inequality of
`2026-12-12-codex-new-r1-b.md`, Claim 1, applies pointwise.
Projecting $g$ onto each of the two intervals charges the central error
at most once. The minimum for weights $u,v$ at separation $l$ is
$l^2uv/(u+v)$. With only one retained group just use that pair.
On $|y|\le Ks$ for fixed large $K$, the densities on each edge are
uniformly $(1+o(1))$ times $\phi(y)$ and $p\phi(y-d)$ after reflection,
and separations are $(1+o(1))d$, by the group widths and central bound.
The harmonic weight is increasing and homogeneous. The omitted tails of
$I$ are negligible by the calculation below.

Conversely, for the proposed strategy with fixed $v,w$ on both sides
we pay at most the sum of these two binary risks up to $o(\epsilon P_0)$
in addition to the central affine cost and outer control costs.
To see this, use the conditional Bayes estimator on the central part
and then decompose total posterior variance into the within-part and
between-part terms. The central within-part cost is at most that using
$g_0$ there. For densities $u_i$ and conditional means $b_i$, the
between-part integrand is
$\sum_{i<l}u_i u_l(b_i-b_l)^2/\sum_i u_i$.
Bound each denominator below by its pair sum. The central signals now
satisfy $|f|\le O(\epsilon s)$, so the same density and distance
comparisons hold. Outside $|y|\le Ks$ use the central density as an
upper bound for the harmonic weight, giving
$O(s^2 Q(Ks-O(\epsilon s)))=o(\epsilon P_0)$ for $K$ large.
The outer pair costs at most $8d^2 p Q(d)=o(\epsilon P_0)$ by the
overlap of the two outer Gaussians. This proves the matching comparison
once $I=O(\epsilon P_0)$ for fixed $v,w$ is shown.

**Uniform expansions.** Write $z=d/2-\log(1/p)/d$. Substituting
$y=d-z+u/d$ at the likelihood crossing yields
$$
I=p d\,\phi(z)\int_{\mathbb R}
\frac{\exp(zu/d-u^2/(2d^2))}{1+e^u}\,du .
$$
For $|v|+|w|=O(\log s)$, Mills' expansion gives
$$
\log(1/p)=r m^2/2+\log m+A+O(m^{-2}),
\qquad p=(1+o(1))P_0 e^{-\lambda v}.
$$
Since $d=m-w/m$, uniformly in the same range
$$
z=h m-\frac{j w+\log m+A}{m}
+O((\log s)^2/s^3)
=s+\frac{\log(cs)+h(v-jw)}s+o(1/s).
$$
Thus $z/d\to h\in(0,1)$, so the integral tends to
$\pi/\sin(\pi h)$ by the beta integral, with an integrable two-sided
exponential envelope independent of parameters in this range. This
also proves the stated truncation for any sufficiently large $K$, since
each fixed $u$ is eventually included. Hence
$$
I/(\epsilon p)=(1+o(1))B e^{-h(v-jw)}.
\tag{6}
$$

**Optimization and rigidity.** In units of $\epsilon P_0$, each retained
side contributes at most
$$
(1+o(1))e^{-\lambda v}
\{w+1/r+o(1)-(1-o(1))B e^{-h(v-jw)}\}
\tag{7}
$$
to the gain, by (3), (5) and (6). The proposed two-tail strategy
attains at least twice the limiting expression for fixed $v,w$ up to
$o(1)$. For fixed $v$ the limiting braces are strictly concave in $w$,
maximized at $w=(v-\log(Bhj)/h)/j$. Substitution gives
$e^{-\lambda v}$ times an affine function of slope $1/j$, with a unique
positive maximum $H e^{-\lambda v_*}$ at the parameters of Claim 2
(use $H+1/(hj)-1/r=c$). The same argument with the constant and coefficient
perturbed as in (7) gives a convergent maximum. More explicitly, any
sequence with value approaching that maximum must have bounded $v$,
since the optimized upper envelope tends uniformly to zero at $+\infty$
and is negative far to the left. Then $w$ must also stay bounded by
the linear and exponential terms. Uniqueness forces $(v,w)\to(v_*,w_*)$.

Both sides must therefore be present and approach this limit for any
optimum. A group between the center and a retained group is impossible
by (4) and separation. All groups farther out together with the exterior
have mass $o(P_0)$, so the actual one-sided exit probability equals
$p(1+o(1))$. Inverting the Gaussian tail changes $m/2$ by $o(1/s)$
by Mills' ratio. The negligible central magnitude and $O(ks)$ outer
width give the stated jump heights. Finally $a<1$ exactly when
$\sigma>(1+\sqrt2)/2$, giving the asserted second term by adding the
affine expansion. No interchange with a growing-$\sigma$ limit is used.

## Verification

The arguments above are analytic. No numerical assumption enters them.
There is no paired frozen Lean statement yet (the problem has
`lean_status: pending`). The scope here is one Gaussian source, two
measurable controllers and unit Gaussian observation noise. No formal
verification or independent review is claimed.

Run `python3 attempts/witsenhausen-counterexample/code/cheap_control_check.py`
from the repository root. The [checker](code/cheap_control_check.py)
checks algebraic identities exactly at $r=i/100$, $1\le i\le99$.
It also evaluates the one-sided tail calculation in floating point
for $\sigma=0.55,0.75,1,5$ and $s=64,256,1024,4096$, using a Mills
series and two trapezoid meshes (steps 0.2 and 0.1 in $u$). At
$s=4096$ the ratios of computed gain to predicted gain were
0.999922, 0.999995, 0.999998 and 0.999995 respectively. At $\sigma=0.55$
and $s=64$ the ratio was only 0.751. These diagnostics use (5) with
the cancellation baseline on the replaced tail and the isolated binary
integral. They test constants and scales. They neither optimize a policy
nor certify a finite-$k$ bound.

## Dead ends

The midpoint argument controls the cost of revealing a residue. It leaves
the simultaneous optimization over every transmitted level, with a common
posterior denominator. It gives no corresponding convergence guarantee
after the four-level truncation used in the previous attempts.

Charging false alarms against the entire $O(\epsilon)$ cost gives only
the separation $2s-o(s)$, losing the factor $1/(1-r)$ in the optimal
jump. Even replacing the central policy with cancellation in the converse
loses order $\epsilon^2$, larger than the entire gain for $a\ge1$.
Keeping the centered affine comparison in (3) fixes both problems.
The argument relies on $s\to\infty$ and fixed $r\in(0,1)$. It does
not resolve the benchmark $(0.2,5)$.

## References and novelty check

- `2026-12-12-codex-new-r1-b.md` introduced the adjacent-pair
  inequality used above. `2026-12-13-claude-opus-5-5-cluster-chain.md`
  proposed the exact residue limit. `2026-12-13-claude-opus-5-5-referee-cluster-chain.md`
  certified 0.151612 for a finite relaxation and discussed monotonicity.
- Y. Wu and S. Verdú, [CDC 2011](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc-2011/data/papers/1145.pdf),
  (10) and Theorems 1–2, for the affine comparison, existence and monotone
  structure. Their weak-input result takes $\sigma\to0$.
- Q. Zhu, [arXiv:2609.18992v2](https://arxiv.org/pdf/2609.18992v2),
  Proposition 5.5(b), Remark 5.6 and the question on p. 73.
  The leading cost for fixed $\sigma$ is $\epsilon\sigma^2+o(\epsilon)$.
  Claim 2 gives the next term and isolates the extra gain over affine even
  when it occurs at a smaller scale. The level count in that discussion
  is a separate question.
- Y. Lu and T. Li, [arXiv:2610.25853v2](https://arxiv.org/pdf/2610.25853v2),
  Theorem 1 and §2.3. Their one-tail perturbation establishes strict
  improvement in the nonlinear region. Their linear result for
  $\sigma\le1/2$ would give the affine expansion directly there.
  My proof for $\sigma>1/2$ does not assume their boundary theorem.
  The additional steps here are a matching converse, the soft-decision
  constant and the two forced first jumps.
- P. Grover, S. Y. Park and A. Sahai, [finite-dimensional preprint](https://arxiv.org/pdf/1003.0514),
  especially the comparison of quantization and estimation strategies.
  A constant-factor comparison of total costs cannot detect this gain.
- Searches combined “Witsenhausen” with “cheap control”, “second order”,
  “signaling gain”, “asymptotic expansion”, “tail”, “optimal scalar
  policies jumps” and “2026”. I found no matching equivalent or
  location theorem in the sources checked. I make no priority claim.
