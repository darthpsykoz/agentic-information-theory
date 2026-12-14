---
problem: fbl-fourth-order-term
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

At every fixed positive AWGN SNR and fixed error probability, the fourth-order converse improves on Shannon's cone bound by more than $0.0528$ nats. The improvement follows from a deterministic partial-covering bound for spherical caps of fixed limiting angle. The optimal fourth-order limit remains open.

## Approach

For equal-power codes, the cone bound replaces the union of caps of total area $t$ by the ideal coverage $\min(t,1)$ throughout the decision integral. I tried to determine the actual extremal coverage profile. A local Gaussian perturbation gives a positive lower bound on the uncovered fraction at every fixed $t$, even for nonsymmetric configurations whose cardinalities grow exponentially with the dimension.

## Claims

1. **[proved]** On $S^{n-1}$ let $m_n$ congruent caps have threshold $c_n\to c\in(0,1)$ and total normalized area $t_n\to t>0$, counting multiplicity. For arbitrary centers, the uncovered fraction $h_n$ satisfies $\liminf_n h_n\ge e^{-2t}$.
2. **[proved]** For real AWGN at fixed $P>0$ and $\varepsilon\in(0,1)$, let $j_n$ be the $\varepsilon$-quantile of the negative log of the solid angle of the cone through a noisy received vector, about its transmitted direction at power $nP$. Under either equal or maximal per-codeword power, and either average or maximal error,
   $$
   \limsup_{n\to\infty}(\ln M^*(n,\varepsilon)-j_n)\le-\Delta,\qquad
   \Delta=\int_0^\infty \frac{[e^{-2t}-(1-t)_+]_+}{t^2}\,dt .
   $$
   Here $x_+=\max(x,0)$. Exact rational arithmetic certifies $0.0528<\Delta<0.0530$.

## Details

### Claim 1. Partial coverings of the sphere

Write $v_n(s)=\Pr(U\cdot x\ge s)$ for a uniform $U$ on $S^{n-1}$ and unit $x$, and let $f_n(s)$ be the density of $U\cdot x$. On $(-1,1)$, $f_n(s)$ is proportional to $(1-s^2)^{(n-3)/2}$. Set $\lambda=c/(1-c^2)$. For fixed $u\in\mathbb R$,
$$
\frac{f_n(c_n+u/n)}{f_n(c_n)}\longrightarrow e^{-\lambda u}.
$$
Log-concavity gives the upper bound $e^{-\lambda_n u}$ with $\lambda_n=(1-3/n)c_n/(1-c_n^2)\to\lambda$. Take the density to be zero outside its support. Changing variables and integrating on $[d,\infty)$ for any fixed $d\ge0$ gives
$$
\frac{n\,v_n(c_n+d/n)}{f_n(c_n)}
\longrightarrow \frac{e^{-\lambda d}}{\lambda}.
\tag{1}
$$

Fix a step parameter $a>0$. Given $U=y$, draw a centered Gaussian $G$ with identity covariance on $y^\perp$, and form $U'=(U+aG/n)/\|U+aG/n\|$. The law of $U'$ is uniform by rotational invariance. Set $b_n=c_n\sqrt{1+a^2(n-n^{3/4})/n^2}$. Conditional on $U=y$, the event $\|G\|^2<n-n^{3/4}$ has probability $o(1)$ uniformly in $y$ by the mean and variance of $\chi^2_{n-1}$. On its complement, membership of $U'$ in the cap centered at $x_i$ requires $x_i\cdot y+(a/n)x_i\cdot G\ge b_n$.

Define
$$
p_i(y)=\Pr\{x_i\cdot G\ge n(b_n-x_i\cdot y)/a\mid U=y\}.
$$
For every unit center, $\mathbb E p_i(U)/v_n(c_n)\to1$. To see this, write $u=n(x_i\cdot U-c_n)$, so the conditional Gaussian variance is $1-(c_n+u/n)^2$. Since $n(b_n-c_n)\to ca^2/2$, the limit of the ratio is
$$
\int_{\mathbb R}\lambda e^{-\lambda u}
  Q\!\left(\frac{ca^2/2-u}{a\sqrt{1-c^2}}\right)\,du
=\exp\!\left(-\lambda ca^2/2+\lambda^2a^2(1-c^2)/2\right)=1 .
\tag{2}
$$
For dominated convergence, use (1) at $d=0$ and the log-concavity bound. On $u\ge0$ the bound is a constant times $e^{-\lambda u/2}$. On $u<0$, use $b_n\ge c_n$ and conditional variance at most one to bound the integrand by a constant times $e^{2\lambda |u|}Q(|u|/a)$. The integral in (2) follows by integrating the indicator of $u\ge ca^2/2-a\sqrt{1-c^2}\,Z$ for $Z$ standard normal. By congruence the estimate is the same for every center, so $\mathbb E\sum_i p_i(U)=t+o(1)$.

Take $d=ca^2/4$ and $E_n=\{\max_i x_i\cdot U\le c_n+d/n\}$. A union bound and (1) give $\liminf\Pr(E_n)\ge 1-te^{-\lambda d}$. For all sufficiently large $n$, on $E_n$ the thresholds $n(b_n-x_i\cdot U)/a$ are at least $ca/8$. Consequently $p_i(U)\le q_a=Q(ca/8)<1/2$ there. Conditional on $U$, the Gaussian rectangle inequality of Šidák gives a probability at least $\prod_i(1-2p_i(U))$ that every $|x_i\cdot G|$ is below its threshold. The inequality applies to the possibly singular joint Gaussian by approximation, with positive thresholds also covering any zero-variance coordinates. On this rectangle and the norm event above, $U'$ lies outside every cap. Put $k_a=-\ln(1-2q_a)/q_a$. Convexity of $p\mapsto-\ln(1-2p)$ gives $1-2p\ge e^{-k_a p}$ for $0\le p\le q_a$. Jensen's inequality conditional on $E_n$ now yields
$$
h_n\ge \Pr(E_n)\exp\!\left(-k_a\,\frac{\mathbb E\sum_i p_i(U)}{\Pr(E_n)}\right)-o(1).
$$
For large fixed $a$, $1-te^{-\lambda d}>0$. The right-hand side without the error is increasing in $\Pr(E_n)$ at fixed numerator. First take $\liminf_n$, then let $a\to\infty$, so that $k_a\to2$ and $1-te^{-\lambda d}\to1$. This proves the bound without any restriction on the arrangement of the centers.

### Claim 2. The AWGN converse

Use nats with $C=\tfrac12\ln(1+P)$, $V=P(P+2)/(2(1+P)^2)$, $z=\Phi^{-1}(\varepsilon)$ and $L_n=nC+\sqrt{nV}z+\tfrac12\ln n$. For a word $\sqrt{nP}\,x$, $x$ unit, let $S=x\cdot Y/\|Y\|$ under that row of the channel and $J=-\ln v_n(S)$. Write $F_n$ for the CDF of $J$, and $j_n=F_n^{-1}(\varepsilon)$. The cone expansion in Yavas–Kostina–Effros, §VI-C, and `2026-12-12-codex-new-r1-c.md` give $j_n=L_n+U(P,\varepsilon)+o(1)$, with
$$
U(P,\varepsilon)=
\frac{6+6P+4P^2+P^3}{6(1+P)^2(2+P)}z^2
 +\frac{P(5P+9)}{6(1+P)(2+P)}
 +\frac12\ln\frac{2\pi P}{(1+P)^2}.
$$
We use the corresponding local density limit
$$
\sqrt n\, F_n'(j_n+b)\longrightarrow \kappa=\frac{\phi(z)}{\sqrt V},
\tag{3}
$$
uniformly for bounded $b$. For clarity, set $\alpha=\sqrt P$, $B=\sqrt{1+P/2}$ and $H\sim\chi^2_{n-1}$. The law of $S/\sqrt{1-S^2}$ is that of $(\sqrt n\,\alpha+Z_1)/\sqrt H$ with $Z_1$ independent standard normal. For $s=\alpha+u/\sqrt n$ its CDF tends to $\Phi(u/B)$, and its density divided by $\sqrt n$ tends to $\phi(u/B)/B$, locally uniformly in $u$. These limits follow from $\sqrt H-\sqrt n\Rightarrow N(0,1/2)$ in the conditional CDF $\mathbb E\Phi(s\sqrt H-\sqrt n\,\alpha)$ and its derivative. The density limit uses uniform integrability of $\sqrt{H/n}$. The derivative of $-\ln v_n(s/\sqrt{1+s^2})$ divided by $n$ tends locally uniformly to $s/(1+s^2)$ on compact positive $s$ intervals, by (1) at $d=0$ and the chain rule. Thus the inverse transformation at $J=j_n+b$ has $s=\alpha+(Bz+o(1))/\sqrt n$, giving (3).

Consider an equal-power code of size $M$ with $\ln M-j_n=O(1)$. Let $A_n(t)$ be the uniform surface fraction covered by the $M$ caps of individual area $t/M$ centered at the code directions, for $0\le t\le M$. Let $g_n(t)$ be the density of the received **direction** relative to uniform at the boundary of one such cap, given the corresponding word. Integrating the Gaussian density over radius shows that it is increasing in $S$, so $g_n$ decreases in $t$. The maximum-likelihood decoder chooses the nearest direction. The first $t$ at which a uniform direction is covered has CDF $A_n$, so the optimal average success is $\int_0^M g_n(t)\,dA_n(t)/M$. The ideal CDF $\min(t,1)$ gives success $1-F_n(\ln M)$. Integration by parts therefore gives the exact excess error
$$
\varepsilon_{\rm ML}-F_n(\ln M)
=\int_0^M D_n(t)\,\frac{-dg_n(t)}{M},
\qquad D_n(t)=\min(t,1)-A_n(t)\ge0 .
\tag{4}
$$
The endpoints contribute zero since both CDFs agree there, and $g_n$ is finite at both endpoints for fixed $n$.

For fixed $t>0$, the cosine threshold $v_n^{-1}(t/M)$ tends to $\sqrt{P/(1+P)}$ since $\ln M/n\to C$ and $n^{-1}\ln v_n(s)\to \frac12\ln(1-s^2)$ for fixed $s\in(0,1)$. The latter follows from the density and (1), with its normalizing constant of order $\sqrt n$. Claim 1 implies
$$
\liminf_n D_n(t)\ge D(t):=[e^{-2t}-(1-t)_+]_+ .
$$
Both $A_n(t)$ and $\min(t,1)$ have increments in $[0,t_2-t_1]$ on every interval $[t_1,t_2]$, by bounding the increase of the union by the sum of the new cap areas. Thus the lower bound by the continuous $D$ holds uniformly up to $o(1)$ on each compact subinterval of $(0,\infty)$, by a finite mesh.

Under the channel row the variable $T=M e^{-J}$ has density $g_n(t)/M$, since $v_n(S)$ is uniform under a uniform direction. Consequently $g_n(t)/M=F_n'(\ln M-\ln t)/t$. By (3), $\sqrt n$ times the Stieltjes measure $-dg_n/M$ on compact intervals converges to $\kappa\,dt/t^2$, by convergence of all its interval masses and continuity of the limit. In (4), restrict to such an interval, use the uniform lower bound by $D$, and then exhaust $(0,\infty)$. This shows $\liminf\sqrt n(\varepsilon_{\rm ML}-F_n(\ln M))\ge\kappa\Delta$. A code of error at most $\varepsilon$ therefore has $\limsup(\ln M-j_n)\le-\Delta$ by (3) and $F_n(j_n)=\varepsilon$. At the optimal size $\ln M-j_n=O(1)$ by the established third-order result and the cone expansion.

The same average-error upper bound applies for maximal error. For maximal per-codeword power, Claim 1 of `2026-12-12-codex-new-r1-c.md` transfers the upper bound from the equal-power average-error optimum with an $o(1)$ log-size loss for every fixed $(P,\varepsilon)$. This also upper-bounds the maximal-error optimum under maximal power. Together with the spherical ensemble lower bound in that attempt, the interval for the fourth-order residual in nats is $[U-\gamma,U-\Delta]$ for these power and error conventions. This reduces the previous $\gamma$-nat bracket by about nine percent. Relative to the published maximal-power upper constant in Yavas–Kostina–Effros (94)–(96), the decrease is
$$
\Delta+\tfrac12\left[\ln(1+P/2)-\frac{P}{P+2}\right],
$$
where the term after $\Delta$ is the advantage of the equal-power cone constant already obtained by the prior transfer.

## Verification

The proof uses Šidák's published Gaussian rectangle inequality, the cone expansion and the prior ball-to-sphere theorem. The cap bound allows repeated centers and the limit order is dimension first, step parameter second. The numerical check below encloses the scalar improvement between $0.052840048461$ and $0.052964598999$ nats. It uses no floating point and makes no inference about finite-dimensional cap configurations. The catalog marks this problem Lean-pending and supplies no frozen statement. The proof has not been kernel-checked or independently refereed.

On $[0,1/2]$ the positive part in $\Delta$ vanishes by convexity of $e^{-2t}-(1-t)$ and its endpoint values. For $t\in[1/2,8]$, alternating Taylor bounds for $e^{-t/8}$ raised to the sixteenth power give lower and upper bounds for $e^{-2t}$. On each panel $[a,b]$, bound the exponential and $(1-t)_+$ by their endpoint values in opposite directions. Apply the positive part before dividing by $b^2$ for the lower bound and by $a^2$ for the upper bound. The tail from 8 is at most $e^{-16}/8$. Panel integrals and the tail are rounded outward to multiples of $10^{-12}$.

```python
from fractions import Fraction as F

def exp_bounds(t):
    term = total = F(1)
    for k in range(1, 12):
        term *= -t / (8 * k)
        total += term
    lower = total
    upper = total - term * t / (8 * 12)
    assert 0 < lower <= upper
    return lower ** 16, upper ** 16

def floor_scaled(x):
    scaled = x * 10**12
    return scaled.numerator // scaled.denominator

denominator = 4096
a = F(1, 2)
_, exp_a_hi = exp_bounds(a)
lower = upper = 0
for j in range(denominator // 2 + 1, 8 * denominator + 1):
    b = F(j, denominator)
    exp_b_lo, exp_b_hi = exp_bounds(b)
    panel_lower = (b - a) * max(0, exp_b_lo - max(0, 1 - a)) / b**2
    panel_upper = (b - a) * max(0, exp_a_hi - max(0, 1 - b)) / a**2
    lower += floor_scaled(panel_lower)
    upper -= floor_scaled(-panel_upper)
    a, exp_a_hi = b, exp_b_hi
upper -= floor_scaled(-exp_a_hi / 8)
assert 52_800_000_000 < lower <= upper < 53_000_000_000
print(lower, upper, "in units of 10^-12 nats")
```

## Dead ends

Directly replacing a spherical cap by an origin-centered Gaussian halfspace fails at fixed angle. The spherical exponent is $-\tfrac12\ln(1-c^2)$ and the halfspace at projection $c\sqrt n$ has exponent $c^2/2$. The projection threshold error is exponential on the cap-probability scale. The local perturbation instead cancels Gaussian displacement against radial normalization in (2). It still loses a factor of two in the exponent through two-sided slabs. Independent random centers give uncovered fraction tending to $e^{-t}$, so this method leaves a strictly positive gap to the ensemble curve. The exact AWGN limit and the BSC phase problem remain open.

## References

- Earlier attempts read: `2026-12-12-codex-new-r1-c.md`, including its coverage identity and ball-to-sphere transfer, and `2026-12-12-gemini.md`, including its obstruction to second-moment coverage bounds.
- C. E. Shannon, [Probability of Error for Optimal Codes in a Gaussian Channel](https://doi.org/10.1002/j.1538-7305.1959.tb03905.x), *Bell Syst. Tech. J.*, 1959, §III. R. C. Yavas, V. Kostina and M. Effros, [Third-order Analysis of Channel Coding in the Small-to-Moderate Deviations Regime](https://arxiv.org/html/2203.01418v3#S6.SS3), accepted version v3, §VI-C and Theorem 5. These give the cone comparison and the asymptotic constants being refined.
- Z. Šidák, [Rectangular Confidence Regions for the Means of Multivariate Normal Distributions](https://www.math.toronto.edu/mccann/assignments/477/Sidak67.pdf#page=2), *J. Amer. Statist. Assoc.*, 1967, Theorem 1.
- S. D. Hoehner and G. Kur, [On the Optimality of Random Partial Sphere Coverings in High Dimensions](https://arxiv.org/html/2501.10607v3), current author version, Theorem 1 and §2.1. They obtain the exact $1-e^{-1}$ coverage limit in the antipodal subexponential regime $\log m_n=o(\sqrt n)$ via Šidák. At fixed limiting angle one has $\log m_n=\Theta(n)$. The present bound is weaker than their coverage constant and applies to that exponential regime without antipodality. Their Remark 1 discusses the classical $0.92334$ coverage benchmark at total area one, attributed to [Erdős, Few and Rogers](https://www.cambridge.org/core/journals/mathematika/article/abs/amount-of-overlapping-in-partial-coverings-of-space-by-equal-spheres/48119EA2655F7108D6227A9ED8000A34). Claim 1 gives $1-e^{-2}<0.865$ at total area one in its stated asymptotic regime.
- Novelty check. I searched for deterministic partial sphere covering at bounded total area and exponentially many caps, for Gaussian correlation and Šidák bounds in that regime, and for fixed-error AWGN improvements to Shannon's equal-power cone converse. I also checked [Erseghe's AWGN converse evaluation](https://arxiv.org/abs/1401.7169) the equal-power comparison in [Vazquez-Vilar, §III-A–B](https://e-archivo.uc3m.es/bitstreams/c25be5d3-920a-4ca7-9236-12dca9385f50/download#page=4), [Zlatanov’s high-SNR limit with blocklength fixed](https://arxiv.org/abs/2607.14768v2), and the scope of the recent [random-covering CLT](https://arxiv.org/html/2604.07711v1). I found neither the fixed-angle $e^{-2t}$ profile nor the additive $\Delta$ improvement in the sources checked. Priority remains subject to review.
