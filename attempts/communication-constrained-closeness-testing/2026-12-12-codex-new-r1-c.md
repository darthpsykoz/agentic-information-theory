---
problem: communication-constrained-closeness-testing
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I obtain matching public-coin bounds for the two models as written. Sequential interaction saves at most a constant factor, and the centralized contribution decreases as the promised TV distance approaches one.

## Approach

Put $M=2^\ell$, $e=\varepsilon$, $\delta=1-e$ and
$$
A=\frac{k}{e^2\sqrt M},\qquad B=\left(\frac{k^2\delta}{e^4}\right)^{1/3}.
$$
For $e$ bounded away from one, compressing as in [D] to $M$ symbols with TV loss of order $\sqrt{k/M}$ and applying [C] already suggests this rate. To retain the overlap dependence, send a bucket and a random sign, and calibrate the quadratic test by the observed number of buckets with repeats. For the converse, use squared posterior means to handle vanishing cell probabilities, then hide light-pair correlations behind a small random common mass.

## Claims

1. **[proved]** $n^*_{\rm NI}\lesssim A+B$.
2. **[proved]** $n^*_{\rm SI}\gtrsim A$ even with the promise that the alternatives have TV exactly $e$.
3. **[proved]** $n^*_{\rm SI}\gtrsim B$ even with full samples. Thus both complexities are $\Theta(A+B)$ with absolute constants, since NI is allowed in SI.

## Details

**1. Signed counts.** Use $b=M/2$ buckets, assigning symbols by a public uniform permutation into groups of sizes differing by at most one. Independently draw public fair signs $\sigma_i$ for symbols. Each user sends its bucket and sign. In a trial take independent Poisson numbers of samples of mean $t=C(A+B)$ per side. Give each received sign a multiplier $+1$ for $P$ and $-1$ for $Q$. Write $T_j$ for the pooled count and $Y_j$ for the sum of multiplied signs in bucket $j$. Reject if
$$
Z=\sum_{j:T_j>0}\frac{Y_j^2-T_j}{T_j}>100\sqrt{1+N},\qquad N=\#\{j:T_j\ge2\}.
$$

Set $s_i=P_i+Q_i$, $d_i=P_i-Q_i$, $S_j=\sum_{i\in j}s_i$, $x_j=tS_j$. Given the public map and signs, $T_j$ are independent Poisson of means $x_j$. Conditional on counts, each sum has independent sign draws of mean $u_j=\sum_{i\in j}\sigma_i d_i/S_j$ by Poisson splitting, independently across buckets (use zero for empty mass). With $f(r)=(r-1)_+$, the conditional mean of $Z$ is $F=\sum_j f(T_j)u_j^2$ and variance is at most $2N+4F$. Indeed each summand for $r\ge2$ is $2/r$ times the sum over unordered pairs of sign products. Centering the signs gives a linear part of variance at most $4(r-1)^2u_j^2/r$ and an orthogonal quadratic part of variance at most $2$. Under equality $F=0$, giving false rejection probability at most $2/100^2$.

For fixed map and signs let $m=\mathbb E Z$, $D=\mathbb E N$. For $T\sim{\rm Poi}(x)$,
$$
g(x)=\mathbb E f(T)=x-1+\exp(-x)\asymp x^2/(1+x),\qquad
\operatorname{Var} f(T)\lesssim g(x).
$$
The first comparison follows by integrating $1-\exp(-x)$. For $x\le1$ use $f(T)^2\le T(T-1)$, and otherwise use the 1-Lipschitz bound on variance via independent copies. Thus $m=\sum_j g(x_j)u_j^2$ and $\operatorname{Var} Z\lesssim D+m$ by total variance.

For a fixed partition define
$$
R=\sum_j\frac{t^2\sum_{i\in j}d_i^2}{1+x_j}.
$$
Then $\mathbb E_\sigma m\asymp R$, and $\mathbb E_\sigma m^2\le3(\mathbb E_\sigma m)^2$ by the fourth moment of a sign sum (expand and keep even multiplicities) and Cauchy–Schwarz. Hence $m\gtrsim R$ with probability at least $1/12$ by Paley–Zygmund. On alternatives, weighted Cauchy–Schwarz gives deterministically
$$
R\ge\frac{4t^2e^2}{k+2t\lceil k/b\rceil}\gtrsim\frac{t^2e^2}{k(1+t/b)}.
$$

Always $D\le b$. Also $D\le\sum_j g(x_j)\lesssim\sum_j x_j^2/(1+x_j)$. In this last sum the diagonal terms contribute at most $R+4t\delta$, since $s_i^2-d_i^2=4P_iQ_i\le4s_i\min(P_i,Q_i)$ and total overlap is at most $\delta$. The off-diagonal terms have expectation at most $4t^2/b$ over the partition, dropping denominators and using pair collision probability at most $1/b$ (at most $\lceil k/b\rceil-1$ companions among $k-1$). Thus with probability at least $1/2$,
$$
D\lesssim\min\{b,R+t\delta+t^2/b\}.
$$
When $t\ge b$, $R\gtrsim te^2 b/k\gtrsim C\sqrt b$. When $t<b$, $R\gtrsim t^2e^2/k$ dominates $t/\sqrt b$ and $\sqrt{t\delta}$ by factors $\gtrsim C$ and $\gtrsim C^{3/2}$ respectively, and $t/\sqrt b\gtrsim C$ since $k>M$. Consequently on the two good events $m/\sqrt{1+D+m}$ is arbitrarily large for large absolute $C$. Markov gives $N\le20D$ with probability at least $0.95$, and Chebyshev gives $Z\ge m/2>100\sqrt{1+20D}$ with probability at least $0.95$.

Run 100 independent trials in parallel and reject on any rejection. The miss probability is at most $(1-0.9/24)^{100}$ and the null error at most $0.02$. Allocate $\lceil 2t\rceil$ users per side per trial and use public Poisson draws to select prefixes, accepting on any overflow. By Chebyshev the additional error is at most $200/t$, below $0.01$ by increasing $C$. Unused users send fixed messages.

**2. Sequential converse.** Let $h=\lfloor k/2\rfloor$. On $h$ pairs put probabilities $(1\pm e z_i)/(2h)$, with independent fair signs $z_i$, ignoring any leftover symbol. Use the same signs for both groups under the null and opposite signs under the alternative, giving TV $e$. Compare each mixture to both groups uniform on the $2h$ points. Fix public coins. At each history the next encoder partitions the points into at most $2M$ cells (even allowing variable lengths).

For history $H_r$ after $r$ messages define
$$
V_r=\sum_i\mathbb E[(\mathbb E[z_i\mid H_r,z_{-i}])^2].
$$
I claim $V_{r+1}-V_r\lesssim e^2 M/h$. The increment is the sum of expected squared posterior updates by martingale orthogonality. Fix a cell and a pair $i$ split by it. Call the point of larger probability in each pair active for the current speaker. Given $H_r,z_{-i}$, let $p$ be the chance the cell contains pair $i$'s active point and $a$ the number of other active points in the cell. Its predictive probability $q$ is at least $(a+p)/(2h)$. The two conditional cell probabilities differ by $e/h$, so Bayes' rule gives the cell contribution to the squared update as
$$
\frac{4p^2(1-p)^2 e^2}{h^2 q}\le\frac{8 e^2}{h}\frac{p}{a+1},
$$
using $p(a+1)\le a+p$ and taking zero for impossible cells. Unsplit pairs contribute zero. The last fraction is the conditional expectation of the indicator that pair $i$ is active in the cell divided by the total active count there ($0/0=0$). Averaging and summing over split pairs therefore costs at most one per cell. This proves the increment bound with $V_0=0$.

Given history alone, the predictive KL to the uniform-input message law is at most the input chi-square by data processing, namely $e^2\sum_i\mathbb E[z_i\mid H_r]^2/h$. Its expectation is at most $e^2 V_r/h$ by Jensen. Summing for $2n$ messages and averaging over public coins gives KL at most $O(n^2e^4M/h^2)$ to the same reference transcript for either mixture. Their TV must be at least $1/3$, so Pinsker and the triangle inequality give claim 2.

**3. Common mass converse.** Put $B_h=(h^2\delta/e^4)^{1/3}$. By claim 2 with full messages ($O(k)$ cells in the same proof), it suffices to treat $B_h>\sqrt h/e^2$, implying $he^4\delta^2>1$ and $B_h<h$. Take $t=cB_h$ for a sufficiently small absolute $c>0$. If $t<100$, the trivial lower bound of one sample gives $n\ge cB_h/100$. Hence assume $t\ge100$.

Independently mark each pair heavy with probability $\rho=\delta t/(1000h)$. Give each side unnormalized mass $1/t$ per heavy pair split equally, and $1/h$ per light pair split as in claim 2 with amplitude $\alpha=\min(2e,1)$. Use shared versus opposite light signs. If $J$ pairs are heavy, both total masses are $L=1-J/h+J/t\ge1$. With probability at least $0.99$, $J/t\le\delta/10$ by Markov. Then after normalization alternative TV is
$\alpha(1-J/h)/L\ge\alpha(1-\delta/10)\ge e$.

Observe independent Poisson counts conditional on these measures with means $8t$ times unnormalized masses. A tester using $\lfloor t\rfloor$ samples per side can be simulated by randomly ordering each side and taking prefixes. Conditional on the measures and totals these are iid from the normalized laws. Shortage probability is at most $16/(49t)$ by Chebyshev on two totals of means $8tL$. Thus such a tester requires TV greater than $1/4$ between the count mixtures, even allowing bad alternatives and shortages.

Yet the count laws factor over pairs. Write $H$ for four independent Poisson counts of mean 4 each, and $G_v$ for the light law, a fair mixture with mean vectors $4u(\mathbf1\pm\alpha v)$ where $u=t/h$. The null and alternative use $v=(1,-1,1,-1)$ and $w=(1,-1,-1,1)$ respectively. For product Poisson masses $f_a,f_b$ with mean vectors $a,b$, summing the exponential series gives
$$
\sum_y f_a(y)f_b(y)/H(y)=\exp((a-4\mathbf1)\cdot(b-4\mathbf1)/4).
$$
Averaging signs and using $v\cdot w=0$ gives
$$
\sum_y (G_v(y)-G_w(y))^2/H(y)
=2\exp(16(1-u)^2)[\cosh(16u^2\alpha^2)-1]\lesssim u^4e^4
$$
since $u,\alpha\le1$. The null density dominates $\rho H$ per pair. Hence total KL from alternative to null is at most the sum of pair chi-squares, $O(hu^4e^4/\rho)=O(c^3)$. Pinsker contradicts the required TV for small $c$.

## Verification

The entry is open with `lean_status: pending`. There is no frozen statement to compare against. This is an unverified mathematical resolution claim for the written model only. I rechecked the one-bit case ($b=1$), odd domains, zero light probabilities, common normalization, and the order of conditioning in claim 2. For $k=2$ there is no admissible integer budget. Rounding a real budget down changes rates by at most a constant. The related blackboard and independence questions remain outside this claim.

## Dead ends

Plain TV compression loses near-disjointness, leaving $k^{2/3}/e^{4/3}$ in place of $B$. Also the uniform lower floor used in [A, Eq. (15)] degenerates at maximal pair bias. The active-count calculation avoids dividing by that floor. The separation in the problem background appears misattributed. [A] treats uniformity under bit budgets and exhibits gains for leaky-query channels. I found no closeness result there supporting a strict gain in this model.

## References

- No prior attempt directory existed. I also checked `attempts/ldp-interactivity-separation/2026-12-12-codex-new-r1-e.md` for the related public-sign method under privacy constraints.
- [A] Acharya, Canonne, Liu, Sun and Tyagi, [Interactive Inference under Information Constraints](https://arxiv.org/pdf/2007.10976), Theorem 6, Corollary 8, Theorem 9 and the conditional information argument around (12)–(15).
- [C] Chan, Diakonikolas, G. Valiant and P. Valiant, [Optimal Algorithms for Testing Closeness of Discrete Distributions](https://arxiv.org/pdf/1308.3946), Theorem 1, §2 Eq. (1) and §4 Proposition 9. The test above modifies their normalized count statistic.
- [D] Acharya, Canonne, Han, Sun and Tyagi, [Domain Compression and its Application to Randomness-Optimal Distributed Goodness-of-Fit](https://proceedings.mlr.press/v125/acharya20a/acharya20a.pdf), §1.2 on the compression factor.
- Canonne and Singh, [Closeness testing from distributed measurements](https://proceedings.mlr.press/v313/canonne26a.html), ALT 2026, abstract and [formal setting on p. 3](https://openreview.net/pdf?id=41UODoC0o1). Their referee gets raw reference samples.
- Web searches included “distributed closeness testing” with “communication”, “closeness testing” with “interactive” and “information constraints”, and extreme-distance searches with “disjoint” and “large distances”. I did not locate the uniform overlap-dependent rate in these checks. I make no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
