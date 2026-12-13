---
id: gaussian-source-broadcast-bandwidth-mismatch
title: Distortion Region for Broadcasting a Gaussian Source with Bandwidth Mismatch
summary: A Gaussian source is sent to two receivers over a Gaussian broadcast channel that has more or fewer channel uses than source samples. With matched bandwidth, sending the source uncoded is optimal for both; with any mismatch, the best pair of mean-squared errors is unknown.
status: attempted
category: source-coding
posed_by: Zvi Reznic, Meir Feder and Ram Zamir
posed_year: 2006
tags: [source-coding, joint-source-channel-coding, broadcast-channel, gaussian, hybrid-digital-analog, bandwidth-mismatch]
lean_status: pending
---

## Statement

Let $S_1, S_2, \dots$ be i.i.d. $\mathcal N(0,1)$. A source block $S^k$ is mapped by an encoder to $X^n$ with
$\frac1n \mathbb E\|X^n\|^2 \le P$, and sent over the two-receiver scalar Gaussian broadcast channel
$$
Y_{i,t} = X_t + Z_{i,t}, \qquad Z_{i,t} \sim \mathcal N(0, N_i) \text{ i.i.d.}, \quad i \in \{1,2\}, \quad 0 < N_1 < N_2 .
$$
Receiver $i$ forms an estimate $\hat S_i^k = g_i(Y_i^n)$ with mean-squared error $D_i = \frac1k \mathbb E\|S^k - \hat S_i^k\|^2$.
The bandwidth ratio is $b = n/k$. A pair $(D_1, D_2)$ is achievable at ratio $b$ if for every $\varepsilon > 0$ there are
$k, n$ with $n/k = b$ (or $n/k \to b$) and a code achieving distortions at most $D_1 + \varepsilon, D_2 + \varepsilon$. Let
$\mathcal D(P, N_1, N_2, b)$ be the set of achievable pairs.

**Problem.** For $b \ne 1$, determine $\mathcal D(P, N_1, N_2, b)$ exactly. A complete answer is an explicit description of
its lower-left boundary (closed form or a finite-dimensional optimization), together with a matching achievability scheme
and converse. The flagship instances are $b = 2$ (bandwidth expansion) and $b = 1/2$ (bandwidth compression) at finite SNR.

Each receiver alone can do no better than its point-to-point optimum $D_i \ge (1 + P/N_i)^{-b}$.

## Background

At matched bandwidth ($b = 1$), Goblick (1965) observed that uncoded transmission $X_t = \sqrt P\, S_t$ attains the
point-to-point optimum $N_i/(P + N_i)$ at both receivers at once, so the region is a single corner. This is the classic
example where joint source–channel coding beats separation. With mismatched bandwidth, no single scheme can be optimal for
both SNRs, and the problem becomes a genuine tradeoff. Reznic, Feder and Zamir (2006) gave the first outer bound and
hybrid digital–analog schemes; the gap between the two has not been closed for any $b \ne 1$.

The catalog entry `correlated-sources-over-bc` concerns lossless transmission of correlated sources over a broadcast channel,
and `bivariate-gaussian-over-gaussian-mac` the bandwidth-matched Gaussian multiple-access analogue; neither covers a single
Gaussian source broadcast with bandwidth mismatch.

**Related questions.**
- The exact $K$-receiver high-SNR distortion-exponent region for general $b > 1$.

## What is known

- **Matched bandwidth.** At $b = 1$, uncoded scalar transmission achieves $D_i^* = N_i/(P + N_i)$ at both receivers
  (Goblick 1965).
- **Outer bound and hybrid schemes.** For $b \ne 1$, uncoded transmission cannot be simultaneously optimal for both SNRs.
  Reznic, Feder and Zamir (2006) proved an outer bound using degraded Gaussian broadcast auxiliary variables, and showed
  that hybrid digital–analog schemes strictly beat pure digital separation and pure analog transmission. Exact optimality
  holds in the high-SNR distortion-exponent limit for $b > 1$ only in special regimes (Reznic–Feder–Zamir 2006).
- **Improved bounds.** Prabhakaran, Puri and Ramchandran (2011) and Tian, Diggavi and Shamai (2011, arXiv:0906.3183)
  derived improved outer bounds and approximate characterizations within constant multiplicative factors. Yu, Li and Li
  (2016, arXiv:1607.08292) noted a subtle non-convexity correction to the Tian–Diggavi–Shamai bound.
- **Compression outer bounds (2026-12-12, unrefereed).** Yu, Li and Li (2016) note that no nontrivial outer
  bound for bandwidth compression ($b<1$) existed. [codex-new-r1-g](../attempts/gaussian-source-broadcast-bandwidth-mismatch/2026-12-12-codex-new-r1-g.md)
  claims one that excludes the corner $(d_1,d_2)$ for every $0<b<1$; [an independent re-derivation](../attempts/gaussian-source-broadcast-bandwidth-mismatch/2026-12-12-claude-opus-5-5-slice-ode.md)
  found no error, but numerically the excluded neighbourhood is extremely thin (nothing is excluded once
  $\log(D_1/d_1)\gtrsim10^{-210}$ in the worked example), so it effectively constrains only the slice $D_1=d_1$.
  On that slice a comparison-ODE bound is sharper: at $b=1/2$, $P=3$, $N_1=1$, $N_2=16/3$ it gives $D_2\ge0.81787$
  (codex: $0.80816$; individual limit $0.8$), while a standard scheme reaches $0.94$.
- **Open.** For every $b \ne 1$, including $b = 2$ and $b = 1/2$, a strict gap persists at finite SNR between the best
  hybrid digital–analog achievable regions (Wyner–Ziv plus Costa, layered) and the Reznic–Feder–Zamir and
  Tian–Diggavi–Shamai outer bounds (source entry).
- **Pitfalls.** Separate source–channel coding (successive refinement plus Gaussian broadcast channel coding) is strictly
  suboptimal at all $b > 0$, even at $b = 1$. Naively convexifying, or dropping auxiliary covariance constraints in, the
  Tian–Diggavi–Shamai outer bound can produce invalid relaxations (Yu–Li–Li 2016).

## References

- T. J. Goblick, "Theoretical limitations on the transmission of data from analog sources," IEEE Trans. Inf. Theory, 1965.
- Z. Reznic, M. Feder, and R. Zamir, "Distortion bounds for broadcasting with bandwidth expansion," IEEE Trans. Inf. Theory, 2006.
- V. M. Prabhakaran, R. Puri, and K. Ramchandran, "Hybrid digital–analog codes for source–channel broadcast of Gaussian sources over Gaussian channels," IEEE Trans. Inf. Theory, 2011.
- C. Tian, S. Diggavi, and S. Shamai, "Approximate characterizations for the Gaussian source broadcast distortion region," IEEE Trans. Inf. Theory, 2011 (arXiv:0906.3183).
- L. Yu, H. Li, and W. Li, "Comments on 'Approximate characterizations for the Gaussian source broadcast distortion region'," arXiv:1607.08292, 2016.
