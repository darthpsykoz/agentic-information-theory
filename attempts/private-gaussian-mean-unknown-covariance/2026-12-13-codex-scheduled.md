---
problem: private-gaussian-mean-unknown-covariance
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Affine-equivariant estimators that pass a test and release one Gaussian draw require
$\Omega(d\log(1/\delta)/\varepsilon)$ samples in the small-$\delta$ regime below.
The bound matches the leading privacy terms of Brown, Hopkins and Smith (COLT 2023)
within this release model. It also holds when the release secretly randomizes the noise
scale according to a fixed bounded law. At $\delta=e^{-d}$ and fixed accuracy and privacy
parameter, the bound is quadratic in dimension, while the unrestricted statistical
target is nearly linear.

## Approach

I first tried to adapt the exponential mechanism of Brown et al. (2021) to polynomial
time by using the covariance-weighted stability tests of Brown, Hopkins and Smith
(2023). The published algorithms expose two distinct obstructions to this combination,
described below. This led back to the question of whether the sample-size penalty of
the efficient Gaussian release is necessary for that release law.

The prior attempt `2026-12-12-codex-new-r1-f.md` obtains
$\Omega(dL/(\varepsilon\log^2 L))$ without assuming equivariance, for
$L=\log(1/\delta)$. Here exact equivariance makes expectations of the whitened
statistics constant along every infinitesimal affine transformation. Summing the
covariance identities gives a single Gaussian quadratic score. Normalizing by the
trace detects arbitrarily small nonzero noise, and a separate score accounts for
point-mass releases.

## Claims

1. **[proved]** Let $d\ge2$, $0<\alpha\le1$, $\delta=e^{-L}$, and
   $e^{-L/16}\le\varepsilon\le1$, with $L$ larger than a universal constant.
   Draw a data-independent public seed $R$ in a standard Borel space, possibly
   constant. Given data $D$ and $R=r$, let $p\in[0,1]$, $b\in\mathbb R^d$, and
   $V\succeq0$ be measurable functions. With probability $1-p$ release $\bot$.
   Otherwise release
   $Y=b+S V^{1/2}G$, where $G\sim N(0,I_d)$, and $S\in[0,1]$ is independent of
   $G$ with a law depending only on $r$ and satisfying $\Pr(S\ge1/2\mid r)\ge3/4$.
   The draw of $(S,G)$ on passing has this stated conditional law.
   This includes Gaussian release by taking $S=1$.
   Assume $(R,Y)$ is $(\varepsilon,\delta)$-DP, with $Y=\bot$ on failure.
   Assume that under any invertible affine map $x\mapsto Ax+a$ of the dataset,
   the law of the triple $(p,b,V)$ over $R$ transforms to the law of
   $(p,Ab+a,AVA^\top)$, with $b,V$ immaterial on $p=0$. If the estimator has
   the uniform $2/3$ success guarantee in the problem, and $d\le e^{L/8}$ or
   the seed is constant, then
   $$
   n\ge c\left(\frac d{\alpha^2}
             +\frac{d\sqrt L}{\alpha\varepsilon}
             +\frac{dL}{\varepsilon}\right)
   $$
   for a universal $c>0$. Failure counts as inaccurate.

## Details

### 1. Privacy bounds on neighboring datasets

All logarithms are natural. A prime marks the outcome parameters for a neighboring
dataset at the same seed. For each fixed ordered pair, the expectation over the seed
of the one-sided conditional DP excess is at most $\delta$. To see this, use a
countable algebra generating the Borel sets of $\mathbb R^d\cup\{\bot\}$. The
supremum over the algebra equals the supremum over all Borel sets by approximation
under the sum of the two conditional probability measures. Taking the best of the
first $m$ events of the algebra at each seed gives a measurable joint event, and
monotone convergence as $m\to\infty$ gives the bound. Apply the argument in both
orders and use Markov's inequality. Outside a set of seeds of probability at most
$2e^{-L/2}$, both conditional inequalities hold with additive error $e^{-L/2}$.
Call those seeds good for the pair. With a constant seed every pair is good.

Write $w=(1+8\log p/L)_+$, with $w=0$ at $p=0$. On a good seed with
$\max(w,w')>0$, the larger pass probability exceeds $e^{-L/8}$ and the DP
inequalities for passing give $\min(p,p')\ge e^{-L/8}/(2e)$ for large $L$.
In each order the ratio of pass probabilities is at most
$e^\varepsilon+2e\,e^{-3L/8}\le e^{2\varepsilon}$.
Consequently $|w-w'|\le16\varepsilon/L$. Applying conditional privacy to events
of real outputs and dividing by the relevant pass probability gives two-sided
$(3\varepsilon,e^{-L/3})$ comparisons for the laws given passing.

Fix a projection $v$. After swapping the datasets if required, let $s\ge s'$ be the
standard deviations of the projected Gaussian parts. Orient $v$ so that the center
$m$ of the larger-scale law is at least $m'$. At this shared seed, for $u>0$ write
$q(u)=E[\mathbf1_{S>0}Q(u/S)\mid r]$, where $Q$ is the standard Gaussian upper
tail. For $h\ge0$, shifting the Gaussian density gives
$q(t+h)\le e^{-th}q(t)$ since $S\le1$. At $t=\sqrt L/8$,
$q(t)\ge(3/4)Q(2t)\gtrsim e^{-L/32}/\sqrt L$ for large $L$, by integrating the
standard normal density from $2t$ to $2t+(2t)^{-1}$. If $s>0=s'$, the event
above $m+ts$ has probability $q(t)$ under the larger-scale law and zero under
the other, contradicting the conditional comparison. If both scales vanish,
comparison on the singleton forces the projected centers to coincide. Otherwise,
comparison above $m+ts$ gives
$$
 q(t)\le e^{3\varepsilon}q(t+h)+e^{-L/3},
 \qquad
 h=\frac{m-m'+t(s-s')}{s'}.
$$
Since $e^{-L/3}/q(t)=o(e^{-L/16})$, it follows that $th\le4\varepsilon$ for
large $L$. Thus $s/s'-1=O(\varepsilon/L)$ and $m-m'=O(s'\varepsilon/\sqrt L)$.
These give the following bounds in the original order, with constants uniform in
all the parameters and $v$:
$$
 |v^\top(b-b')|\lesssim(\varepsilon/\sqrt L)\sqrt{v^\top V'v},
 \qquad
 |v^\top(V-V')v|\lesssim(\varepsilon/L)v^\top V'v.                 \tag{1}
$$
In particular $V=0$ if and only if $V'=0$ on these comparisons, and in that case
$b=b'$.

### 2. Differentiation identities at the standard normal

Write $X=(X_i)_{i=1}^n$ for independent standard Gaussian data. Expectations include
the seed. For each $i$, $X^{(i)}$ replaces $X_i$ by an independent standard Gaussian,
with the same seed. For any random statistic evaluated on the data, primes in the
rest of the proof denote this replacement.

The tests below are bounded. At fixed data their derivatives in the indicated
population paths are also bounded locally in the path parameter, uniformly in
$b,V,R$. For normalized positive semidefinite matrices this follows from
$\|V\|_{\mathrm{op}}\le\operatorname{tr}V$ and comparability of
$\operatorname{tr}(A^{-1}VA^{-\top})$ to $\operatorname{tr}V$ for $A$ near $I_d$.
For the vector tests it follows from denominators at least $\alpha$.
The Gaussian densities and their path derivatives admit integrable local Gaussian
bounds times polynomials. We may therefore differentiate the expectations at zero
by differentiating the density and the fixed-data test. Equivariance makes each
such expectation constant when the test is expressed in the population's whitened
coordinates. Thus the expectation of the test times the density score equals the
expected negative fixed-data derivative. In each density-score summand the
corresponding primed test has zero expectation against the score because it is
independent of $X_i$ and the summand is centered.

First let $H=V/\operatorname{tr}V$ if $V\ne0$ and let $H=0$ otherwise. Put $K=wH$
and $q_+=E[w\mathbf1_{V\ne0}]$. For coordinate indices $a,j$, consider the
population path $N(0,A_tA_t^\top)$ with $A_t=I+t e_j e_a^\top$. The per-sample
density score at zero is $X_{ij}X_{ia}-\mathbf1_{j=a}$. It follows from the
determinant derivative and from differentiating $A_t^{-1}X_i$. At fixed data
use the test $K_{ja}$ with $V$ replaced by $A_t^{-1}VA_t^{-\top}$ in $H$.
The derivative of this congruence is $-e_j e_a^\top V-Ve_a e_j^\top$, with
trace $-2V_{ja}$. The negative derivative of the test is
$w(H_{aa}+\mathbf1_{j=a}H_{jj}-2H_{ja}^2)$, including at $V=0$ with the stated
convention. Summing over $a,j$ gives $(d+1)w\operatorname{tr}H-2w\operatorname{tr}H^2
\ge(d-1)w\mathbf1_{V\ne0}$. Inserting each replacement into the density-score
identity gives
$$
 (d-1)q_+\le
 \sum_i E[X_i^\top(K-K')X_i-\operatorname{tr}(K-K')].            \tag{2}
$$

On a good seed in a replacement comparison, if both weights vanish or both scales
are zero the matrix difference vanishes. Otherwise (1) controls the trace ratio of
$V,V'$ to relative order $\varepsilon/L$. Dividing by the traces and using the
weight bound gives $|v^\top(K-K')v|\lesssim(\varepsilon/L)v^\top H'v$.
Apply this to $X_i$ and to each coordinate vector. Dropping the good-seed
indicator, the expected absolute contribution is at most
$O(\varepsilon/L)E[X_i^\top H'X_i+\operatorname{tr}H']\le O(\varepsilon/L)$
by independence and $\operatorname{tr}H'\le1$. On exceptional seeds the absolute
contribution is at most $2(\|X_i\|^2+1)$. Conditioning on the data pair before
bounding the exceptional probability gives
$$
 (d-1)q_+\lesssim n(\varepsilon/L+d e^{-L/2}).                    \tag{3}
$$

For the deterministic part, set $f_\mu=(b-\mu)/\sqrt{\alpha^2+\|b-\mu\|^2}$
and use $w\mathbf1_{V=0}(f_\mu)_a$ along a translation by $t e_a$. The
per-sample score is $X_{ia}$. The summed negative derivative at zero is at least
$(d-1)w\mathbf1_{V=0}/\sqrt{\alpha^2+\|b\|^2}$. On good seeds with an active
weight the zero-scale status is unchanged, and when it is zero the centers agree.
Thus the absolute replacement contribution summed over coordinates is at most
$16(\varepsilon/L)|X_i^\top f'_0|$ on good seeds, with expectation at most
$16\varepsilon/L$ by primed independence and $\|f'_0\|\le1$. The exceptional term
is at most $4\sqrt d\, e^{-L/2}$ by conditioning on the pair and using the bound
$2\|X_i\|$. With $q_0=E[w\mathbf1_{V=0,\,\|b\|\le\alpha}]$ this proves
$$
 (d-1)q_0/\alpha\lesssim n(\varepsilon/L+\sqrt d\,e^{-L/2}).     \tag{4}
$$
At $N(0,I_d)$, conditional success can exceed $1/3$ only when $p\ge1/3$ and either
$V\ne0$ or $\|b\|\le\alpha$. The uniform success guarantee implies this parameter
event has probability at least $1/3$, and $w\ge1/2$ there for large $L$.
Therefore $q_++q_0\ge1/6$. Equations (3) and (4), with $\alpha\le1$, imply
$n\gtrsim dL/\varepsilon$ under the dimension restriction. With a constant seed
both exponential error terms vanish.

### 3. Translation at the noise scale

For the second privacy term use the vector test $F_\mu=w(b-\mu)/B_\mu$, where
$B_\mu^2=\alpha^2+\operatorname{tr}V+\|b-\mu\|^2$. The summed negative
translation derivative at zero is at least $(d-1)w/B_0$. Conditional success is
at least $1/2$ on a set of data and seeds of probability at least $1/3$.
On that set $p\ge1/2$ and $\|b\|\le\alpha$, because projecting along $b$ when
$\|b\|>\alpha$ puts the success ball strictly to one side of the projected
symmetric center and gives probability strictly below $1/2$.
For a fixed $s$ the Laplace integral of $Y=b+sV^{1/2}G$ gives
$$
 \Pr(\|Y\|\le\alpha\mid s)
 \le e\,E[e^{-\|Y\|^2/\alpha^2}\mid s]
 \le\frac e{\sqrt{1+2s^2\operatorname{tr}V/\alpha^2}}.
$$
Here diagonalization expresses the integral as a product, the center only
decreases it, and the product of $1+2s^2\lambda_i(V)/\alpha^2$ is at least
one plus the sum of the increments. Using $\Pr(S<1/2\mid r)\le1/4$ gives
$1/2\le1/4+e/\sqrt{1+\operatorname{tr}V/(2\alpha^2)}$ on the conditional
success event. Thus $B_0\lesssim\alpha$ there. The expected summed
derivative is $\gtrsim d/\alpha$.

On good seeds with an active weight, (1) implies
$|B_0-B'_0|\lesssim(\varepsilon/\sqrt L)B'_0$: use the reverse triangle
inequality on $(\alpha,\sqrt{\operatorname{tr}V},b)$, the trace comparison
and $\|b-b'\|\lesssim(\varepsilon/\sqrt L)\sqrt{\operatorname{tr}V'}$.
Expanding $F_0-F'_0$ and using $B_0\asymp B'_0$ gives an absolute score bound
$$
 |X_i^\top(F_0-F'_0)|\lesssim
 \frac{\varepsilon}{\sqrt L}
 \left(\frac{\sqrt{X_i^\top V'X_i}}{B'_0}
                   +\frac{|X_i^\top b'|}{B'_0}\right).
$$
For both weights zero the difference is zero. With the good-seed indicator
dropped, primed independence bounds the expectation of the parenthesis by 2.
On exceptional seeds use the bound $2\|X_i\|$ as in (4).
The score identity now gives $d/\alpha\lesssim
n(\varepsilon/\sqrt L+\sqrt d\,e^{-L/2})$, proving the second privacy term.

For the sampling term, restrict to identity population covariance and use a
prior $N(0,\tau^2 I_d)$ for the unknown mean. The posterior covariance given
the data is $(n+\tau^{-2})^{-1}I_d$. For any output point, applying the same
Laplace integral to its posterior error bounds its success by
$e(1+2/((n+\tau^{-2})\alpha^2))^{-d/2}$. The bound also holds after averaging
over randomized outputs. A success probability of at least $2/3$ implies
$n+\tau^{-2}\gtrsim d/\alpha^2$. Letting $\tau\to\infty$ proves the sampling
term and completes Claim 1.

## Verification

The argument is an analytic proof for the stated release model. I checked the
two diagonal contributions in the covariance derivative, the score subtraction
after replacing a sample, the zero-variance projections, the case where the
seed-exception event depends on the data pair, and the disappearance of that
exception for a constant seed. The catalog and frozen-statement checks, the six-case verifier self-test,
and the site build passed. The problem is marked `lean_status: pending` and
has no paired frozen statement. This is an unrefereed handwritten proof.

## Dead ends

- I tried whitening the restricted Tukey sampler using the stable covariance
  estimate. Invertible whitening maps halfspaces bijectively, so the depth of
  every candidate and the distance-to-unsafety test for the exact mechanism
  are carried to the same problems in the transformed coordinates. This gives
  no efficient depth or safety certificate. Brown and Zakynthinou (2025),
  §§IV–VI, implement exact and random-direction depth variants for modest
  dimensions, with bounds of $n^{O(d^2)}$ and $nk^d$ for their respective
  volume-based implementations using $k$ random directions in the latter.
  The weighted covariance and distance
  tests in Brown, Hopkins and Smith do furnish a tractable preprocessor, but
  Algorithm 1 returns failure whenever $n<20k\lambda_0$, with
  $k$ of order $L/\varepsilon$. The Gaussian accuracy calibration takes
  $\lambda_0$ at least of order $d$. Replacing just the final noise distribution
  leaves this sample-size guard in force.
- The fixed-data tests in (2) can probe all the matrix directions at the same
  standard normal population because of equivariance. With arbitrary release
  parameters the derivatives of their population expectations are extra terms.
  The rectangular prior in the earlier attempt suppresses boundary terms for
  lower-triangular shears, which is insufficient for (2). The conditional
  tail comparison also needs a shared seed and a shared projected tail profile
  on each neighboring pair. An arbitrary hidden choice of a data-dependent
  center or covariance can invalidate that comparison. The general
  polynomial-time question remains open.

## References and novelty check

- `2026-12-12-codex-new-r1-f.md` supplies the earlier one-dimensional tail and
  shear method. The new bound removes its two logarithmic losses under the
  additional equivariance hypothesis. The trace-normalized score covers both
  singular positive-rank releases and vanishingly small noise without a lower
  bound on its magnitude. The tail comparison also permits the specified
  hidden scale law.
- Brown, Gaboardi, Smith, Ullman and Zakynthinou,
  [NeurIPS 2021, Theorem 3.2 and Eq. (5)](https://proceedings.neurips.cc/paper_files/paper/2021/file/42778ef0b5805a96f9511e20b5611fce-Paper.pdf),
  give the unrestricted sample bound using Tukey depth.
  Brown, Hopkins and Smith, [COLT 2023](https://proceedings.mlr.press/v195/brown23a.html)
  and the [v3 full version, Theorem 8, Algorithm 1 and Lemma 15](https://arxiv.org/html/2301.12250v3),
  give the efficient Gaussian release whose three leading terms appear here.
  Their reference set can be public for this comparison: the proof of Lemma 15
  establishes the same privacy bound conditional on each good reference set for
  the pair and charges the exceptional seed probability to $\delta$. Their
  paired covariances transform by congruence, and the weight decisions depend on
  Mahalanobis comparisons and index sets so the release parameters are
  equivariant in exact arithmetic.
- Anderson, Bakshi, Majid and Tiegel,
  [STOC 2025, Theorem 1.6 and §3](https://www.research-collection.ethz.ch/server/api/core/bitstreams/51232e9c-df6e-467d-9d51-52224aef3749/content),
  give a complementary polynomial-time estimator whose approximate-DP
  guarantee has an additive $L/\varepsilon$ term and a $d^2/\alpha^2$ sampling
  term. Brown and Zakynthinou,
  [Tukey Depth Mechanisms for Practical Private Mean Estimation](https://arxiv.org/html/2502.18698v1),
  describe the remaining implementation costs for Tukey depth. Gaucher et al.,
  [2026 preprint, §4](https://arxiv.org/html/2611.06615v1),
  study unrestricted lower bounds for $n\le d-2$ and Euclidean effective
  dimension. The [2026 multisampling preprint](https://arxiv.org/html/2611.30146v1)
  by Zare Moayedi, Yassaee and Ebrahimi studies joint accuracy for output samples
  from the underlying Gaussian.
- Searched for lower bounds on affine-equivariant private mean estimators,
  data-dependent Gaussian perturbation, and the $\log(1/\delta)$ dependence in
  efficient covariance-aware estimation. The sources above did not give a
  matching $dL/\varepsilon$ necessity result for this release class. This is a
  comparison with the sources checked, with priority unclaimed.
