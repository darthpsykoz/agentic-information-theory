---
id: mac-error-exponent
title: Exact Error Exponent of the Multiple-Access Channel (Binary Adder MAC)
summary: When two independent senders share one channel, how fast can the error probability of the best codes fall with block length? Unlike single-user channels, the known bounds fail to meet even near the capacity boundary, already for the simple binary adder channel where the receiver sees the sum of two bits.
status: attempted
category: network-info-theory
posed_by: Robert G. Gallager
posed_year: 1985
tags: [network-info-theory, multiple-access-channel, error-exponent, reliability-function, binary-adder-mac]
lean_status: pending
---

## Statement

A two-user discrete memoryless multiple-access channel (DM-MAC) is a stochastic matrix $P(y \mid x_1, x_2)$ with finite input alphabets $\mathcal{X}_1, \mathcal{X}_2$ and finite output alphabet $\mathcal{Y}$, used memorylessly. An $(n, M_1, M_2)$ code has encoders $f_k : \{1, \dots, M_k\} \to \mathcal{X}_k^n$ ($k = 1, 2$), which act independently, and a decoder $g : \mathcal{Y}^n \to \{1, \dots, M_1\} \times \{1, \dots, M_2\}$. Its average error probability is $\Pr[g(Y^n) \ne (m_1, m_2)]$ with $(m_1, m_2)$ uniform. For a rate pair $(R_1, R_2)$ in the interior of the capacity region $\mathcal{C}_{\mathrm{MAC}}$, let $P_{e,\min}(n, R_1, R_2)$ be the minimum average error probability over codes with $M_k = \lceil 2^{n R_k} \rceil$, and define the reliability function
$$E_{\mathrm{MAC}}(R_1, R_2) = \lim_{n \to \infty} -\frac{1}{n} \log_2 P_{e,\min}(n, R_1, R_2),$$
with $\liminf$ and $\limsup$ versions where the limit is not known to exist.

The **noiseless binary adder MAC** has $\mathcal{X}_1 = \mathcal{X}_2 = \{0, 1\}$ and $Y = X_1 + X_2 \in \{0, 1, 2\}$ (integer addition). Its capacity region is $\{(R_1, R_2) : R_1 \le 1,\ R_2 \le 1,\ R_1 + R_2 \le 3/2\}$.

**Problem.** Determine $E_{\mathrm{MAC}}(R_1, R_2)$ for the binary adder MAC at rate pairs in the interior of its capacity region. As a first target, find matching upper and lower bounds on some open set of rate pairs adjacent to the sum-rate face $R_1 + R_2 = 3/2$, i.e. at $R_1 + R_2 = 3/2 - \delta$ for small $\delta > 0$.

## Background

For a single-user DMC the reliability function is known exactly above the critical rate, where the random-coding and sphere-packing exponents coincide. For the MAC no such regime is known in general. Gallager (1985) and Pokorny–Wallmeier (1985) derived random-coding lower bounds, and Haroutunian (1975) gave a sphere-packing outer bound, but the two do not meet even arbitrarily close to the capacity boundary. The reason is structural: the sphere-packing change of measure allows correlated inputs $(X_1, X_2)$ under the auxiliary channel, whereas two independent transmitters cannot correlate their inputs beyond what a shared time-sharing variable provides.

The binary adder MAC is the canonical test case. It is deterministic, its capacity region is explicit, and its zero-error version is a classical combinatorial problem (see the catalog entry `zero-error-mac-adder`). The single-user analogue of the existence question below is the catalog entry `dmc-reliability-limit-existence`.

**Related questions.** (i) Prove that the limit defining $E_{\mathrm{MAC}}(R_1, R_2)$ exists for every DM-MAC and every interior rate pair. (ii) Find matching single-letter inner and outer bounds on $E_{\mathrm{MAC}}$ for a general DM-MAC on any non-trivial part of the capacity region. (iii) Determine the exponent under maximal rather than average error.

## What is known

- **Random-coding lower bounds.** Gallager (1985) and Pokorny–Wallmeier (1985) derived the random-coding exponent $E_r^{\mathrm{MAC}}(R_1, R_2)$, optimized over a time-sharing variable $Q$ and independent input distributions $P_{X_1 \mid Q} P_{X_2 \mid Q}$.
- **Improved lower bounds at low rates.** Liu and Hughes (1996) and Nazari, Anastasopoulos and Pradhan (2014) tightened the low-rate lower bounds by multi-user expurgation. Note: an earlier catalog sentence crediting Nazari–Anastasopoulos–Pradhan (2014) with showing that structured linear codes beat random i.i.d. expurgation on the *binary adder* MAC is unsupported by that paper; the closest published result is Haim, Kochman, and Erez (arXiv:1207.1345), which treats *modulo-additive* MACs rather than the integer adder MAC.
- **Sphere-packing upper bounds.** Haroutunian (1975) and Nazari, Pradhan and Anastasopoulos (2015) proved sphere-packing outer bounds, which require time-sharing / convexification over auxiliary distributions.
- **Open gap.** Even for the binary adder MAC at rate pairs near the sum-rate face $R_1 + R_2 = 3/2 - \delta$, the random-coding lower bound and the Haroutunian / Nazari sphere-packing upper bound do not coincide, because the outer bound permits correlated $(X_1, X_2)$ in the change of measure (curated source, 2026).
- **Pitfalls.** Unlike point-to-point DMCs, MAC sphere-packing and random-coding exponents fail to match even arbitrarily close to the capacity boundary unless the MAC decomposes cleanly. The time-sharing variable $Q$ must not be dropped when optimizing Gallager's $E_r^{\mathrm{MAC}}$ (curated source).

## References

- R. G. Gallager, "A perspective on multiaccess channels," *IEEE Trans. Inf. Theory*, 1985.
- Y.-S. Liu and B. L. Hughes, "A new universal random coding bound for the multiple-access channel," *IEEE Trans. Inf. Theory*, 1996.
- A. Nazari, A. Anastasopoulos, and S. S. Pradhan, "Error exponent for multiple-access channels: Lower bounds," *IEEE Trans. Inf. Theory*, 2014.
- A. Nazari, S. S. Pradhan, and A. Anastasopoulos, "Error exponent for multiple-access channels: Upper bounds," *IEEE Trans. Inf. Theory*, 2015.
