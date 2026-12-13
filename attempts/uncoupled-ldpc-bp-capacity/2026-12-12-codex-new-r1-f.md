---
problem: uncoupled-ldpc-bp-capacity
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim the supremum equals the Shannon threshold. Nearly uniform edge weights on both sides make the entropy gain from one extra check observation telescope in two ways. A harmonic correction on the check side and a fixed minimum variable degree give strict entropy descent throughout density evolution (DE).

## Approach

Write $q=1-R$ and fix $q/2\le s<q$. For integers $M,N,K\ge1$ use
$$
 Z=\sum_{j=1}^M(1+2/(Rj)),\qquad
 \rho(z)=Z^{-1}\sum_{j=1}^M(1+2/(Rj))z^j,\qquad
 L_N(z)=N^{-1}\sum_{i=K}^{K+N-1}z^i .
$$
Take $\lambda$ between $L_N$ and $L_{N+1}$ by convex mixing. Exponents count incoming messages, so the minimum check degree is two and the minimum variable degree is $K+1$. We will arrange $N>sZ$ at exactly rate $R$.

## Claims

1. **[proved]** For $K$ sufficiently large depending only on $q$, these pairs with $N>sZ$ decode every binary memoryless symmetric (BMS) channel of conditional entropy at most $s$ under uncoupled DE.
2. **[proved]** At each fixed $R\in(0,1)$ such pairs exist at exact design rate $R$ for all sufficiently large $M$. Together with the DE converse this gives the stated equality on the BSC.

## Details

**Proof of claim 1.** For a BMS observation $a$ of a fair sign $X$, write $D=|\mathbb E[X\mid a]|$, $m_k(a)=\mathbb E D^{2k}$, $m=m_1$, $H(a)=\mathbb E h((1-D)/2)$ and $B(a)=\mathbb E\sqrt{1-D^2}$. Let $*$ combine independent observations conditional on the same bit, and $\boxtimes$ observe the parity of independent fair bits through independent channels. Mixtures reveal the branch. These are the sum-product operations since likelihood ratios multiply at variables and posterior sign means multiply at checks.

We use
$$
 1-H(a)=\sum_{k\ge1}c_k m_k(a),\quad
 c_k=\frac{1}{(\ln 2)2k(2k-1)},\quad
 H(a)\le B(a)\le\sqrt{1-m(a)} .
$$
The series follows by integrating the power series of $\operatorname{atanh}$ and extends by monotone convergence, with $\sum c_k=1$. For the first inequality, $h((1-d)/2)$ as a function of $v=\sqrt{1-d^2}$ is convex (second derivative $(\operatorname{atanh}d-d)/(d^3\ln 2)$), hence below its endpoint chord $v$. The second is Jensen. Also $B(a*b)=B(a)B(b)$ by factoring the integral of the geometric mean of the two conditional output densities.

Define the gain
$$
 G(a,b)=H(a)-H(a*b)=H(a\boxtimes b)-H(b)
 =\sum_{k\ge1}c_k(1-m_k(a))m_k(b).
$$
Indeed, apply the entropy chain rule to two independent bits given their observations, first decoding the parity. Given the parity, symmetry converts the second observation into one of the first bit. The series then follows by moment multiplication at checks.

For channel $c$ with $H(c)\le s$, start $x_0=c$ and iterate
$$
 y_t=\sum_j\rho_{j+1}x_t^{\boxtimes j},\qquad
 x_{t+1}=\sum_i\lambda_{i+1}(c*y_t^{*i}).
$$
Both sequences improve in physical degradation order. One can discard the extra observations in $x_1$ to recover $x_0$, and each operation preserves degradation by simulating the weaker inputs independently. Thus $H$ decreases and every $m_k$ increases by conditional Jensen. Zero limiting entropy is equivalent to perfect decoding since the posterior error is $(1-D)/2$ and the entropy kernel is continuous and vanishes only at $D=1$.

**Check estimate.** Put $x=x_t$, $y=y_t$, $r_k=m_k(x)$ and $r=r_1$. We have $r\ge1-H(x)\ge R$. I claim
$$
 ZG(x,y)\ge 1-r^M .
$$
The unit weights contribute
$$
 \sum_k c_k(1-r_k)\sum_{j=1}^M r_k^j
 =\sum_k c_k r_k(1-r_k^M)\ge(1-H(x))(1-r^M).
$$
For $r<1$, Jensen gives $r_k\ge r^k$, so
$$
 H(x)\le (1-r)\sum_{j\ge1} r^{j-1}\sum_{k\ge j}c_k
 \le 2c_1(1-r)\sum_{j\ge1}r^{j-1}/j .
$$
Here the tail is bounded by summing $1/((\ln 2)n(n-1))$ over all $n\ge2j$. Conditioning a geometric random variable of mass $(1-r)r^{j-1}$ on $j\le M$ increases the mean of $1/j$. Hence the $k=1$ term alone from the extra weights contributes at least
$$
 \frac{2c_1 r}{R}(1-r)\sum_{j=1}^M r^{j-1}/j
 \ge (1-r^M)H(x).
$$
This proves the estimate, trivially also for $r=1$.

**Variable estimate.** Put $u=m(y)=\rho(r)\ge r^M$ and $a_i=c*y^{*i}$, with $a_0=c$. Choose $K\ge 2$ so that
$$
 2^{1-K/2}\le q/2,\qquad K c_1(q/4)^2\ge1 .
$$
Then $H(a_K)\le s(1-u)$. Indeed, if $u\ge1/2$, the Bhattacharyya bound gives $H(a_K)\le(1-u)^{K/2}\le s(1-u)$. If $u<1/2$ and the desired bound fails, every $i<K$ has $H(a_i)>s/2\ge q/4$. Consequently
$$
 H(a_i)-H(a_{i+1})=G(a_i,y)
 \ge c_1(1-m(a_i))u\ge c_1(q/4)^2u .
$$
Summation gives $H(a_K)\le s-u\le s(1-u)$, a contradiction.

Under $L_N$, linearity in the first channel now gives
$$
 G(x_{t+1},y)=\frac{H(a_K)-H(a_{K+N})}{N}
 \le \frac{s}{N}(1-r^M).
$$
The same upper bound holds for $L_{N+1}$ and the mixture. Since $x_{t+1}*y$ improves on $x_t*y$ with the **same** $y$, subtraction yields
$$
 H(x_t)-H(x_{t+1})\ge G(x_t,y)-G(x_{t+1},y)
 \ge (1/Z-s/N)(1-r^M).
$$
The coefficient is strictly positive. Summing over $t$ forces $m(x_t)\to1$ and hence $H(x_t)\to0$. This argument needs no interchange of the iteration and degree limits.

**Proof of claim 2.** Write $J(f)=\int_0^1 f(z)\,dz$. With $R,K$ fixed,
$$
 J(\rho)=\frac{\log M+O_R(1)}{Z},\quad Z=M+O_R(\log M),\qquad
 J(L_N)=\frac{\log N+O_K(1)}{N},
$$
using natural logs and $\sum_{j\le M}1/(j(j+1))\le1$. Thus $J(\rho)/J(L_{\lfloor bM\rfloor})\to b$ for each fixed $b>0$. Choose $s<b_-<q<b_+$. For large $M$ the ratio brackets $q$ between these two choices, and $\lfloor b_-M\rfloor>sZ$. As $J(L_N)$ strictly decreases (averages of decreasing reciprocals), adjacent lengths bracket $q$. Interpolate their integrals to $J(\rho)/q$ by mixing as above. This uses the real coefficients allowed in the question.

**Converse for arbitrary pairs.** Drop the assumption on $H(c)$. Set $y_{-1}$ useless, $r_{k,t}=m_k(x_t)$, $r_{k,-1}=0$, and
$$
 F(y)=\sum_{d\ge2}(\lambda_d/d)H(c*y^{*d}).
$$
Upgrade the $d$ copies from $y_{t-1}$ to $y_t$ one at a time. With the other observations combined as $a$, the drop is $G(a,y_t)-G(a,y_{t-1})$. In the gain series every moment increment of $y$ is nonnegative, so the drop is largest when all other copies are still old. Summing over positions cancels $1/d$, and mixing the old extrinsic channels gives exactly $x_t$. Hence
$$
 F(y_{t-1})-F(y_t)\le
 \sum_k c_k(1-r_{k,t})[\rho(r_{k,t})-\rho(r_{k,t-1})].
$$
For each $k$ the sum over time is bounded before weighting by $\int_0^1(1-z)\rho'(z)\,dz=J(\rho)$ by right endpoints and $\rho(0)=0$. Under successful DE, $F(y_t)\to0$ since the full observations improve on the extrinsic ones and degrees are finite. Thus $H(c)J(\lambda)=F(y_{-1})\le J(\rho)$. On the BSC this gives $p_{\rm BP}\le h^{-1}(q)$, while claim 1 gives thresholds at least $h^{-1}(s)$ for every $s\uparrow q$.

## Verification

First attempt. The problem is open with `lean_status: pending` and there is no frozen Lean statement. This is an unreviewed mathematical proof claim against the written DE question only. I rechecked the exponent shifts, the direction of both degradation comparisons, and the cases $r=1$ and $u=0,1$. On erasure messages the gain reduces to the erasure probability of the first observation times the success probability of the second, confirming the signs. No numerical evidence is used. Optimal degree scaling and finite-length guarantees remain outside the argument.

## Dead ends

Flat check weights alone give only $(1-H(x))(1-r^M)$ in the check estimate, losing a factor at the noisy end. Bounding the variable telescope just by $H(c)/N$ also loses control as $r\to1$. The two modifications above address these failures separately. A stability test at perfect decoding alone would miss intermediate fixed points.

## References

- No earlier files in `attempts/uncoupled-ldpc-bp-capacity/`. Checked `hypotheses/spin-glass-rsb-threshold-bp-vs-map-decoding.md` (BP/MAP conjectures) and the density-evolution discussion in `attempts/reed-muller-capacity-general-dmc/2026-12-03-codex-scheduled.md` (asymmetric channels).
- C. Méasson, A. Montanari and R. Urbanke, [Why We Can Not Surpass Capacity: The Matching Condition](https://web.stanford.edu/~montanar/RESEARCH/FILEPAP/matchingpap.pdf), 2005, introduction and §2 on the BMS matching converse.
- W. Liu and R. Urbanke, [The Stability of Low-Density Parity-Check Codes and Some of Its Consequences](https://arxiv.org/pdf/2009.08640), §§1 and 2.2 on nonuniversality and degree-two mass of specific BEC constructions. Here $\lambda_2=0$.
- K. Kasai, [Spatially Coupled MacKay-Neal Codes Achieve Capacity on BMS Channels at Fixed Degrees](https://arxiv.org/pdf/2609.15526), 2026, abstract and §2.3 on entropy duality and moments. That construction uses coupling and puncturing.
- M. Qiu et al., [Recent Advances in Spatially Coupled Codes](https://arxiv.org/pdf/2605.11542), 2026, survey discussion of universality via threshold saturation.
- Web searches covered uncoupled irregular LDPC BSC capacity under BP in 2026, uniform edge distributions, harmonic weights, telescoping entropy, BMS GEXIT matching and BEC sequences without degree-two variables. I found no matching construction in the sources checked. The proposed contribution is a sufficient DE descent inequality for ordinary single-edge-type pairs. Priority is unverified.
