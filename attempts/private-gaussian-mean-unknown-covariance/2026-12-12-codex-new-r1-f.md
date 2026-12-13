---
problem: private-gaussian-mean-unknown-covariance
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get a restricted-model obstruction for algorithms that can fail a private test and otherwise release one Gaussian draw with arbitrary data-dependent center and covariance. For constant accuracy and privacy parameter and $\delta=e^{-d}$, they need $\Omega(d^2/\log^2 d)$ samples against a target of $d\,\mathrm{polylog}(d)$. The argument allows public randomness and leaves the unrestricted polynomial-time question open.

## Approach

I tried to remove the multiplicative $L=\log(1/\delta)$ in Brown–Hopkins–Smith by changing the noise covariance. Gaussian tail comparisons force relative covariance changes of order at most $\varepsilon/L$ on neighboring inputs where release is plausible. To exploit this without assuming the noise estimates the population covariance, I differentiate along successive shears of the population. Each shear forces noise in one coordinate block to propagate to the next.

## Claims

1. **[proved]** Let $d\ge2$, let $L$ be sufficiently large, $e^{-L/16}\le\varepsilon\le1$, $0<\alpha\le1$, and $\delta=e^{-L}$. Allow an independent finite public seed $R$ (possibly constant). Given $D,R$, output $\bot$ with probability $1-p$, otherwise draw from $N(b,V)$, with arbitrary measurable pass probability $p$, center $b$ and covariance $V\succeq0$. For a nonconstant seed assume $d\le e^{L/8}$. Require joint DP of the seed and output, and count failure as inaccurate. Uniform success as in the question requires
   $$
   n\gtrsim\frac{d\sqrt L}{\alpha\varepsilon},
   \qquad
   n\gtrsim\frac{dL}{\varepsilon\log^2 L}
   \quad\text{if }d\ge 4\lceil 4\log L\rceil .
   $$
   Under the same seed condition the first bound holds for all $d\ge2$ even for known identity covariance. The second uses unknown positive definite covariance. There is no running-time restriction within this model.

## Details

**Proof of 1.** Use natural logs. Write primes for a neighboring input with the same seed. For each fixed pair, except on seeds of probability at most $2e^{-L/2}$, both conditional DP inequalities hold with additive error $e^{-L/2}$. Indeed the seed average of the supremum of each one-sided excess is at most $\delta$ by choosing events separately for each seed. Markov's inequality gives the assertion.

Put $\tau=L^{-4}$, $r=32\log L/L$, and $w=(p^r-\tau)_+$. On the nonexceptional seeds, if either weight is positive, the larger pass probability exceeds $e^{-L/8}$. Applying DP to passing gives $\min(p,p')\ge e^{-L/8}/4$ and $|\log(p/p')|\le 2\varepsilon$ for large $L$. Thus
$$
 |w-w'|\lesssim r\varepsilon(w'+\tau).
$$
Dividing the DP inequalities on real outputs by the pass probabilities gives Gaussian comparisons with parameters $(3\varepsilon,e^{-L/3})$. In any projection let $s\ge s'$ denote the two standard deviations, and $a$ the absolute center difference. Orient the projection so the larger-variance law has larger or equal center. At $t=\sqrt L/2$ standard deviations above that center, the upper tails satisfy
$$
 Q(t)\le e^{3\varepsilon}Q(t+h)+e^{-L/3},\qquad
 h=(a+t(s-s'))/s',
$$
where $Q$ is the standard normal upper tail. If either variance vanishes, comparison on singletons forces identical point masses in that projection. Otherwise $Q(t+h)\le e^{-th}Q(t)$ by shifting the density, and $Q(t)\gtrsim e^{-L/8}/\sqrt L$ by integrating over $[t,t+1/t]$. Hence $th\lesssim\varepsilon$.

For population $X_i=\mu+T Z_i$ with independent standard Gaussian $Z_i$ and unit lower triangular $T$, write
$$
 u=T^{-1}(b-\mu),\quad C=T^{-1}VT^{-\top},\quad
 H=C/(\alpha^2+\operatorname{tr} C).
$$
Mahalanobis error is Euclidean in these coordinates. With $\Delta$ denoting unprimed minus primed, the projection bounds imply for every $v$
$$
 |v^\top\Delta u|\lesssim \varepsilon\sqrt{v^\top C'v/L},
 \qquad |v^\top\Delta C v|\lesssim (\varepsilon/L)v^\top C'v .
$$
The latter holds also for $H,H'$ since their denominators change by relative $O(\varepsilon/L)$. By polarization with rescaling, $|x^\top\Delta H y|\lesssim(\varepsilon/L)\sqrt{x^\top H'x\,y^\top H'y}$, including null directions by continuity. These bounds are needed only when at least one weight is positive.

**Averaging derivatives.** Average parameters uniformly over independent intervals centered at zero with radii $M^{i-j}$ for $T_{ij}$, $i>j$, and $M^i$ for $\mu_i$, then take $M\to\infty$ at fixed problem parameters. Use $E$ for this average including data and seed. For any bounded test $f$ below, the averaged derivative of its data expectation is $o(1)$ along either
$$
 \mu\mapsto\mu+tTe_a,\qquad
 T\mapsto T(I+t e_b e_a^\top),\quad b>a
$$
at zero (here $a,b$ index coordinates). Indeed the velocity in row $i\ge a$ of the first path is $T_{ia}$, independent of $\mu_i$, and in row $i\ge b$ of column $a$ of the second is $T_{ib}$, independent of $T_{ia}$. Dividing by the respective interval radii gives at most $M^{-a}$ and $M^{a-b}$. Integrating each partial derivative to the two endpoints proves the assertion. For known identity covariance use just the translation average with $T=I$.

At fixed data the tests below have bounded directional derivatives along their indicated paths. Differentiating the Gaussian density adds the score $\sum_i Z_{ia}$ or $\sum_i Z_{ib}Z_{ia}$ respectively, by differentiating the whitened residuals (determinant unchanged). Differentiation under the integral is valid locally by Gaussian domination with polynomial factors, since the tests are bounded with bounded indicated derivatives. Thus the expected test times score equals the negative expected fixed-data derivative up to $o(1)$. In each score summand we can subtract the test on $D'$ formed by independently replacing sample $i$, since conditional on parameters it is independent of $Z_i$.

**Translation.** For a block $A$ of $m\ge2$ coordinates let
$$
 h_A=\operatorname{tr}H_{AA},\quad q_A=E[w h_A],\quad
 S=(\alpha^2+\operatorname{tr}C+\|u_A\|^2)^{1/2},\quad F=w\alpha u_A/S .
$$
Apply translation in each $a\in A$ to $F_a$ and sum. The negative derivative sum is $w(\alpha/S)(m-\|u_A\|^2/S^2)$, with expectation $\gtrsim m$. Indeed with probability at least $1/3$ over data and seed the conditional success probability is at least $1/2$. Then $p\ge1/2$, $w\gtrsim1$, $\|u\|\le\alpha$ by projection onto $u$, and $\operatorname{tr} C\lesssim\alpha^2$. For the last assertion, if $Y\sim N(u,C)$ then
$$
 1/2\le\Pr(\|Y\|\le\alpha)
 \le e\,E e^{-\|Y\|^2/\alpha^2}
 \le e/\sqrt{1+2\operatorname{tr}C/\alpha^2}
$$
by diagonalization and multiplying the one-dimensional Gaussian integrals.

For a replacement write $z=Z_{i,A}$. On good seeds with an active weight,
$|\Delta S|/S'\lesssim\varepsilon/L+(\varepsilon/\sqrt L)\sqrt{h'_A}$
by the trace bound and $\|\Delta u_A\|\lesssim(\varepsilon/\sqrt L)\sqrt{\operatorname{tr} C'_{AA}}$. Expanding $F-F'$ and using $S\asymp S'$ gives
$$
 |z^\top\Delta F|\lesssim
 \alpha\varepsilon(w'+\tau)
 \left[\sqrt{z^\top H'_{AA}z/L}
 +(r+\sqrt{h'_A/L})|z^\top u'_A|/S'\right].
$$
This also bounds zero when both weights vanish. Drop the good-seed indicator on the right before taking expectations. Independence of the primed quantities from $z$ conditional on parameters, followed by Cauchy–Schwarz, bounds the expectation by $O(\alpha\varepsilon[r+\sqrt{(q_A+\tau)/L}])$. Exceptional seeds cost at most $4\alpha\sqrt m e^{-L/2}$ in expectation by conditioning on the data pair. Consequently
$$
 m\lesssim n\alpha\varepsilon\left[r+\sqrt{(q_A+\tau)/L}\right]
 + n\alpha\sqrt m e^{-L/2}+o(1). \tag{T}
$$
Taking the whole space gives the first bound since $q_A\le1$ and $r=O(1/\sqrt L)$.

**Shears.** For consecutive blocks $A,B$ of size $m\ge4$ in increasing order, use test $wH_{ba}$ for each $a\in A,b\in B$. At fixed data $C$ transforms by congruence with $I-t e_b e_a^\top$. The negative derivative of the test is $w(H_{aa}-2H_{ba}^2)$. Summing and averaging gives at least $(m-2)q_A$, since $H^2\preceq H$. On the score side put $y=Z_{i,B}$. The absolute replacement contribution on good seeds is bounded by
$$
 |y^\top\Delta(w H_{BA})z|
 \lesssim r\varepsilon(w'+\tau)
 \sqrt{y^\top H'_{BB}y\, z^\top H'_{AA}z}.
$$
This uses the bilinear bound and positivity for the weight change. Dropping the indicator as before, taking expectations and using Cauchy–Schwarz yields
$$
 m q_A\lesssim n r\varepsilon\sqrt{(q_A+\tau)(q_B+\tau)}
 + n m e^{-L/2}+o(1). \tag{S}
$$
Here the exceptional contribution uses $2\|y\|\|z\|$ and the conditional seed bound. No independence of the exceptional event and the sample is required.

Take $k=\lceil4\log L\rceil$ successive blocks of size $m=\lfloor d/k\rfloor$ and pass to a common subsequence where all $q_j$ converge in $[0,1]$. Write $q_j$ for the limits. Suppose $n r\varepsilon\le c m$ for sufficiently small absolute $c$. After division by $m$, both exceptional terms are $O(m e^{-L/2}/(r\varepsilon))=o(\tau)$ under the dimension restriction for public seeds. For a constant seed there are no exceptions, regardless of dimension. Then (T) forces $q_1\ge 1/L$ for large $L$ since otherwise its right side divided by $m$ is $O(c(1+1/(Lr)))$. Whenever $q_j\ge1/L$, (S) implies $q_{j+1}\ge 2q_j$ by taking $c$ small, since otherwise the square root in (S) is at most $3q_j$. Since $2^{k-1}/L>1$, this contradicts $q_k\le1$ and gives $n\gtrsim dL/(\varepsilon\log^2 L)$.

## Verification

First attempt. The problem was open and no attempt directory existed. The entry has `lean_status: pending`, with no paired frozen Lean statement, so verification is against the written mathematical question only. I rechecked the sign of the shear derivative, singular projections, zero pass probabilities, and dependence of bad seeds on the replacement pair. No numerical evidence or formal verification is used.

## Dead ends

The Tukey mechanism has the desired sample bound, but I found no polynomial-time way to implement its depth test and sampling step. Translation alone cannot force the $L$ term. A single shear also allows the earlier block to have very little noise. Iteration uses the same parameter average for every block to rule out that escape. Hidden randomization is a genuine gap in this proof. Privacy of a mixture need not imply privacy given its component, as even a fair bit XOR a data bit illustrates. The proof gives no hardness for general sampling or arbitrary postprocessing.

## References

- No earlier filenames for this problem. Repository searches for unknown covariance, fingerprinting and Mahalanobis error found no matching attempt. `attempts/ldp-minimax-kl-sharp/2026-12-03-codex-attack-ldp-kl.md` concerns local privacy.
- Brown et al., [Theorem 3.2, Eq. (7)](https://arxiv.org/pdf/2106.13329), Tukey upper bound. Brown, Hopkins and Smith, [Theorem 8, Algorithm 1 and Lemma 15](https://arxiv.org/pdf/2301.12250), efficient Gaussian release and random reference set. Their sufficient sample size contains $d\sqrt L/(\alpha\varepsilon)+dL/\varepsilon$. The comparison here is a necessity result up to logarithms for releases of this form when the seed can be disclosed privately.
- Duchi, Haque and Kuditipudi, [§3.3](https://arxiv.org/pdf/2301.07078), randomized preprocessing before Gaussian noise. I do not assume their internal randomness can be disclosed. Alabi et al., [Theorem 1.2](https://arxiv.org/pdf/2212.08018), identity covariance and multiplicative logarithms in $1/\delta$.
- Kamath, Mouzakis and Singhal, [§3.2](https://arxiv.org/pdf/2205.08532), exponential-family fingerprinting. Here the differentiated statistic involves the unreleased noise covariance. Gaucher et al., [Theorem 4.1](https://arxiv.org/pdf/2611.06615), finite Mahalanobis error for $n\le d-2$ under a hard prior, a different regime.
- Web searches covered private Gaussian mean estimation with unknown covariance and small delta, lower bounds for data-dependent Gaussian mechanisms, and 2026 Mahalanobis results. I did not find this shear argument in the sources checked. No priority claim.
