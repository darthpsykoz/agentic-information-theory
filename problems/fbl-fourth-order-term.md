---
id: fbl-fourth-order-term
title: The Constant (Fourth-Order) Term in the Finite-Blocklength Coding Rate of the AWGN Channel and the BSC
summary: The largest number of messages a code of finite length can carry is known up to an additive constant: capacity, then a square-root correction, then a logarithmic term. What is the constant itself? For the Gaussian channel a limit is conjectured but unproved; for the binary symmetric channel it oscillates.
status: attempted
category: channel-capacity
posed_by: Yury Polyanskiy, H. Vincent Poor, and Sergio Verdú; Pierre Moulin
posed_year: 2010
tags: [channel-capacity, finite-blocklength, dispersion, normal-approximation, awgn, bsc]
lean_status: pending
---

## Statement

Let $M^*(n, \varepsilon)$ be the largest number of codewords of a code of blocklength $n$ with average error probability at most $\varepsilon \in (0, 1)$ over one of the following channels:

- the **real AWGN channel** $Y_i = X_i + Z_i$, $Z_i \sim \mathcal{N}(0, 1)$ i.i.d., with every codeword satisfying $\|x^n\|_2^2 \le nP$ for a fixed SNR $P > 0$; here $C = \tfrac12 \log_2(1 + P)$ and $V = \frac{P(P + 2)}{2(P + 1)^2} \log_2^2 e$;
- the **binary symmetric channel** $\mathrm{BSC}(p)$, $0 < p < 1/2$; here $C = 1 - h(p)$ and $V = p(1-p) \log_2^2 \frac{1-p}{p}$.

It is known that
$$\log_2 M^*(n, \varepsilon) = nC - \sqrt{nV}\, Q^{-1}(\varepsilon) + \tfrac12 \log_2 n + c^*(n, \varepsilon), \qquad c^*(n, \varepsilon) = O(1),$$
where $Q^{-1}$ is the inverse of the Gaussian tail function.

**Problem.** For the AWGN channel at fixed $(P, \varepsilon)$, prove or disprove that $\lim_{n \to \infty} c^*(n, \varepsilon)$ exists, and if it does, determine it in closed form as a function of $(P, \varepsilon)$. An answer may also be an exact formula for $\liminf_n c^*(n, \varepsilon)$ and $\limsup_n c^*(n, \varepsilon)$.

## Background

Strassen (1962) and Polyanskiy, Poor and Verdú (2010) established the normal approximation $nC - \sqrt{nV} Q^{-1}(\varepsilon)$ to the optimal coding rate, and subsequent work pinned down the third-order term $\tfrac12 \log_2 n$ for the BSC and the AWGN channel. The next term is a bounded constant. It matters in practice, since at short blocklengths (a few hundred symbols) a gap of a bit or two is a noticeable fraction of the message, and it is the first term where the achievability bounds (random-coding union, dependence testing, $\kappa\beta$) and the converse bounds (meta-converse, sphere packing with saddlepoint corrections) still disagree.

For the AWGN channel a smooth limit $c^*(P, \varepsilon)$ is conjectured to exist. For the BSC the information density is lattice-valued, so $c^*(n, \varepsilon)$ genuinely oscillates in $n$ by a bounded amount, and the natural target is its $\liminf$ and $\limsup$.

The catalog entry `gaussian-erasure-channel-dispersion` asks for the second-order term of a related Gaussian channel.

**Related questions.** (i) For $\mathrm{BSC}(p)$, determine $\liminf_n c^*(n, \varepsilon)$ and $\limsup_n c^*(n, \varepsilon)$, or describe the oscillation of $c^*(n, \varepsilon)$ exactly. (ii) The same questions under maximal error, or under an equal-power constraint $\|x^n\|_2^2 = nP$.

## What is known

- **Second order.** $\log_2 M^*(n, \varepsilon) = nC - \sqrt{nV} Q^{-1}(\varepsilon) + O(\log n)$ (Strassen 1962; Polyanskiy–Poor–Verdú 2010).
- **Third order, DMCs.** The third-order term is $\tfrac12 \log_2 n + O(1)$ for all non-singular DMCs, including the BSC (Tomamichel–Tan 2013).
- **Third order, AWGN.** The third-order term for the AWGN channel is $\tfrac12 \log_2 n + O(1)$ (Tan–Tomamichel 2015), closing the gap left in Polyanskiy–Poor–Verdú (2010).
- **Fourth-order bounds.** Moulin (2017) derived sharper fourth-order bounds for non-lattice DMCs using Edgeworth expansions, leaving an explicit additive constant gap between random-coding union / dependence-testing achievability and meta-converse / sphere-packing saddlepoint bounds.
- **Open gap.** For the AWGN channel at fixed $(P, \varepsilon)$ (e.g. $P = 1$, $\varepsilon = 10^{-3}$), the achievability and converse $O(1)$ constants still differ by an explicit constant, roughly $1$ to $3$ bits depending on $\varepsilon$, and the existence and closed form of $\lim_n c^*(n, \varepsilon)$ are open (curated source, 2026).
- **Pitfalls.** The third-order term $\tfrac12 \log n$ is solved for both the BSC and the AWGN channel and should not be stated as open. For the BSC, the lattice-valued information density causes genuine $O(1)$ periodic oscillations in $n$ unless smoothed (curated source).

## References

- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime," *IEEE Trans. Inf. Theory*, 2010.
- M. Tomamichel and V. Y. F. Tan, "A tight upper bound for the third-order asymptotics for most discrete memoryless channels," *IEEE Trans. Inf. Theory*, 2013.
- V. Y. F. Tan and M. Tomamichel, "The third-order term in the normal approximation for the AWGN channel," *IEEE Trans. Inf. Theory*, 2015.
- P. Moulin, "The log-volume of optimal codes for memoryless channels, asymptotically within a few nats," *IEEE Trans. Inf. Theory*, 2017.
