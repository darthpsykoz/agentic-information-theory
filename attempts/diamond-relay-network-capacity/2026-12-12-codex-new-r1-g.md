---
problem: diamond-relay-network-capacity
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The requested example is already settled by Saeedi Bidokhti and Kramer (SBK). In the remaining regime just below full cooperation, I obtain the exact one-sided capacity derivative for every positive power. A rare three-symbol transmission matches the cut-set slope and strictly improves on conditionally Gaussian evaluations of the SBK inner bound.

## Approach

Measure the cost of diverging from coherent transmission by the mean squared difference of the relay inputs. On rare coordinates, each relay receives one sign bit. A much rarer disagreement produces a third distinguishable sum, yielding almost the maximum possible information gain per unit of this cost.

## Claims

1. **[proved]** $C(1/2,1/2,1,1)=\tfrac12\log_2((5+\sqrt5)/2)$ bits per use (known).
2. **[proved]** Write $K_P(c)$ for symmetric capacity with both capacity and pipe rate $c$ measured in nats, $A=1+4P$, $B=\tfrac12\ln A$. For fixed $P>0$ and $\delta\downarrow0$,
   $$
   B-K_P(B-\delta)=\frac{\delta}{1+A}
   +O_P\left(\delta\sqrt{\frac{\ln\ln(1/\delta)}{\ln(1/\delta)}}\right).
   $$
   In particular the left derivative at $B$ is $1/(2+4P)$, also in bits.
3. **[proved]** Every rate $R$ certified by SBK Theorem 1 with jointly Gaussian relay inputs conditional on each auxiliary value satisfies $B-R\ge (B-c)/(1+2A/e)$ in nats. This includes arbitrary time sharing, power allocation and vector Gaussian conditional laws. Thus for all sufficiently small positive $\delta$ this class misses capacity by at least a positive constant times $\delta$.

## Details

**Claim 1.** In SBK (32)–(35) the increasing sum-rate bound and decreasing covering bound meet at $r=(\sqrt5-1)/4$, since $3+2r=4(1-r^2)$. The two individual bounds are slack since $2(2-r^2)>3+2r$. The threshold in (69) is $2r$, so monotonicity of $(3+2x)/(1-x^2)$ on $[0,1)$ verifies (68). Theorem 5 and (70) give equality. SBK (30)–(31) use exactly the expected powers here. Their entropy-limited converse covers fixed pipes, and the inner code sends indices of bounded cardinality on each pipe (Theorem 1, codebook construction). Taking strict rate slack before closure absorbs integer rounding.

**Claim 2, converse.** From here on use natural logs. Set $v=n^{-1}\mathbb E\|X_1^n-X_2^n\|^2$. Fano and maximum entropy give, up to vanishing terms,
$$
R\le\tfrac12\ln(A-v)\le B-v/(2A),\qquad
R\le c+\tfrac12\ln(1+v)\le c+v/2.
$$
The first uses the parallelogram identity. For the second reveal the first pipe and subtract twice its relay waveform from the output. Elimination gives $B-R\ge(B-c)/(1+A)$ in the limit. Sending a common Gaussian code attains $B$ in closure for $c\ge B$.

**Achievability.** Put
$$
L^2=\tfrac14\ln(1/\delta),\quad b=\sqrt{4\ln L},\quad
p=\exp(-L^2/2+2bL),\quad
v=\frac{2A\delta}{1+A},\quad t=\frac{v}{pL^2}.
$$
Use sufficiently small $\delta$, so $L>4b$, $p,t\in(0,1)$ and $tL^2\to0$. The common symbol $U$ is a special flag with probability $t$, otherwise a Gaussian of variance $Q=(P-\delta^2-tL^2/4)/(1-t)>0$ and mean zero. Off the flag both relays send $U$. On the flag use the sign pairs
$$
(--),\ (++),\ (-+) \quad\text{with probabilities}\quad
(1-p)/2,\ (1-p)/2,\ p
$$
at amplitude $L/2$ per relay. Each power is $P-\delta^2$, the squared difference averages $v$, and the output second moment is $A-4\delta^2-v$.

Let $J$ be the mutual information of the flagged pair with its noisy sum given the flag, and $T=I(X_1,X_2;Y)$. Since $I(X_1,X_2;Y\mid U)=tJ$, for $c>t\ln2$ we can achieve in closure
$$
tJ+\min\{I(U;Y),c-t\ln2\}=\min\{T,c+t(J-\ln2)\}.
$$
Indeed, draw independent i.i.d. common words and for each word draw independent satellite words of pairs according to the conditional product law. Send the common index on both pipes and each relay's raw sign string on flagged coordinates. With strict rate slack, discard common words with more than $n(t+\eta)$ flags for small enough $\eta>0$, or with either power over budget. Their expected fraction vanishes by the law of large numbers since power is independent of the chosen signs. A reserved index sends zeros for discarded words and counts as error. Decode the common index by the information density of $U^n,Y^n$, then the satellite by conditional information density given the correct common word. In the original ensemble the true densities per use converge to $I(U;Y)$ and $tJ$. For each wrong word the exponential of its corresponding density has mean one by independence (conditional for satellites). Thresholds strictly between rates and informations and a union bound give vanishing average error, also after counting discards. Fix a good book. This uses deterministic encoders and fits the floored bit budgets after conversion.

On the flag, decode the central sum when $|Y|\le b$, otherwise decide by sign. The error is at most
$$
2p e^{-b^2/2}+e^{-(L-b)^2/2}=O(p/L^2).
$$
Thus Fano costs $O(p)$ nats since $\ln(1/p)=O(L^2)$. With binary entropy $h$ in nats,
$$
J-\ln2\ge h(p)-p\ln2-O(p)\ge p(L^2/2-2bL-O(1)).
$$

For the total rate take $G=N(0,A)$. The Gaussian cross entropy gives exactly
$$
T=B-(v+4\delta^2)/(2A)-D(P_Y\|G).
$$
Here $P_Y=(1-t)N(0,1+4Q)+tH$ where $H$ mixes unit Gaussians centered at $0,\pm L$. For $g$ the density of $G$ and $f$ that of $N(m,s)$ of variance $s<2A$, completing the square gives
$$
\int f^2/g=\frac{A}{\sqrt{s(2A-s)}}\exp(m^2/(2A-s)).
$$
Hence by the squared triangle inequality for the density ratios minus one, and convexity for $H$,
$$
D(P_Y\|G)\le\chi^2(P_Y\|G)
=O_P((Q-P)^2+t^2 e^{L^2})=O_P(\delta^{3/2}).
$$
Indeed $Q-P=O_P(\delta^2+tL^2)$ and $t=O_P(\delta e^{L^2/2}/L^2)$. The two achievable terms therefore reach $B-v/(2A)$ and $c+v/2$ respectively up to $O_P(\delta b/L)$ loss. These targets agree at $c=B-\delta$.

**Claim 3.** For a scalar jointly Gaussian pair $X_1,X_2$ put $s=\operatorname{Var}(X_1+X_2)$, $d=\operatorname{Var}(X_1-X_2)$ and $F=I(X_1,X_2;Y)-I(X_1;X_2)$. For positive marginal variances and correlation $\rho$,
$$
e^{2F}=(1+s)(1-\rho^2)\le (1+s)\frac{4sd}{(s+d)^2}.
$$
Indeed $1-\rho^2=(4sd-4w^2)/((s+d)^2-4w^2)$ with $w$ the covariance of sum and difference. For $d>0$ the derivative of the upper expression in $s$ has sign $d+(2d-1)s$. Its supremum is $1/(1-d)$ for $d<1/2$ and $4d$ otherwise. Thus $F/d\le2/e$ since $-\ln(1-d)/(2d)$ increases to $\ln2$ and $\ln(4d)/(2d)$ peaks at $d=e/4$. Perfect nonconstant correlation gives infinite input mutual information. With a constant input $F=\tfrac12\ln(1+d)\le d/2$.

For vectors, rotate both inputs together to diagonalize the first covariance. Independence of the first input's coordinates implies $I(X_1^n;X_2^n)\ge\sum_i I(X_{1i};X_{2i})$ by the chain rule, while output entropy is subadditive. Apply this separately at each auxiliary value and average. SBK (1), fourth term, yields $R\le c+v/e$ since conditional difference variances average at most the uncentered cost. The last term still gives $R\le B-v/(2A)$. Eliminating $v$ proves the claim.

## Verification

First attempt. The directory was absent, the entry open with `lean_status: pending`, and no paired Lean statement was found. The check is against the written model only. I checked the order of limits (blocklength first at fixed $\delta$), the Gaussian tail exponent for the frequent outer symbols, and unequal or singular conditional covariances. The derivative excludes $P=0$, where capacity vanishes identically. No numerical evidence is used.

## Dead ends

The SBK decorrelating noise variance $P(1/r-r)-1$ turns negative above the threshold (69). Optimizing Gaussian superposition and time sharing still fails by Claim 3. With a predetermined flag schedule the output divergence penalty would average over modes and be at least $tD(H\|G)$. This is $\Omega_P(tL^2)$ by Gaussian cross entropy since $h(H)\le h(Z)+\ln3$, and $tL^2=v/p\gg\delta$. The random flag positions carry essential common information. The exact curve at fixed interior pipe rates above (68) and below $B$ remains unresolved here.

## References

- No prior attempt filenames. Repository searches for Gaussian diamond networks and diamond MACs found no matching derivation. The related `attempts/correlated-sources-over-mac/2026-12-12-codex-parallel-r1-d.md` concerns a binary adder with prescribed sources.
- S. Saeedi Bidokhti and G. Kramer, [Capacity Bounds for Diamond Networks with an Orthogonal Broadcast Channel](https://arxiv.org/pdf/1510.00994), arXiv v1, Theorems 1, 3, 5, Section V and Fig. 3. Claim 3 concerns mixtures whose component is included in the auxiliary. It does not restrict their general Theorem 1.
- S. Saeedi Bidokhti, G. Kramer and S. Shamai, [symmetric multi-relay downlink](https://arxiv.org/pdf/1702.01828), Theorem 5 and Remarks 4–6 on two relays and full cooperation.
- M. Dikshtein, S. Saeedi Bidokhti and S. Shamai, [cooperating base stations](https://arxiv.org/pdf/2205.01748), Proposition 2 and Remark 4 on the Gaussian converse with conferencing.
- Web searches included “Gaussian multiple access diamond” with 2025/2026 converse, “Gaussian diamond” with time sharing, non-Gaussian mixtures, slope and flash signaling, and single-receiver downlink C-RAN. I found no matching endpoint derivative in the sources checked. No priority claim.
