---
id: mac-second-order-region
title: Second-Order Coding Region of the Two-User Multiple-Access Channel
summary: For a single-user channel the backoff from capacity at finite block length is governed by one number, the dispersion. For two senders sharing a channel, the corresponding second-order region is unknown, even for the Gaussian multiple-access channel, because no converse matches the best inner bounds.
status: attempted
category: network-info-theory
posed_by: Vincent Y. F. Tan and Oliver Kosut
posed_year: 2014
tags: [network-info-theory, multiple-access-channel, finite-blocklength, dispersion, second-order-asymptotics, gaussian-mac]
lean_status: pending
---

## Statement

Consider the two-user **Gaussian multiple-access channel** $Y = X_1 + X_2 + Z$, $Z \sim \mathcal{N}(0, 1)$ i.i.d., in which encoder $k \in \{1, 2\}$ maps its message $m_k \in \{1, \dots, M_k\}$ to a codeword $x_k^n$ with $\|x_k^n\|_2^2 \le n P_k$, the two messages are independent and uniform, and the decoder must recover both. Let $P_e$ be the average joint error probability. The capacity region $\mathcal{C}_{\mathrm{MAC}}$ is the set of $(R_1, R_2)$ with $R_k \le \tfrac12 \log_2(1 + P_k)$ and $R_1 + R_2 \le \tfrac12 \log_2(1 + P_1 + P_2)$.

Fix $\varepsilon \in (0, 1)$ and a boundary point $(R_1, R_2) \in \partial \mathcal{C}_{\mathrm{MAC}}$. A pair $(L_1, L_2) \in \mathbb{R}^2$ is **second-order achievable** if there are codes of every large blocklength $n$ with
$$\liminf_{n \to \infty} \frac{\log_2 M_k - n R_k}{\sqrt{n}} \ge L_k \quad (k = 1, 2), \qquad \limsup_{n \to \infty} P_e \le \varepsilon.$$
The **second-order coding region** $\mathcal{L}(\varepsilon; R_1, R_2)$ is the closure of the set of second-order achievable pairs.

**Problem.** Determine $\mathcal{L}(\varepsilon; R_1, R_2)$ exactly for the Gaussian MAC at every boundary point, including points in the relative interior of the sum-rate face $R_1 + R_2 = \tfrac12 \log_2(1 + P_1 + P_2)$ and the two corner points. A first target is any boundary point on the sum-rate face at which a converse matching the best known inner bound is proved.

## Background

Second-order (dispersion) analysis refines capacity by the $\sqrt{n}$ backoff needed at blocklength $n$ and error $\varepsilon$. For point-to-point channels it is completely understood. For the MAC, the information density is a vector: on the sum-rate face three mutual-information constraints are relevant, and their joint fluctuations have a non-trivial covariance. Inner bounds come from multivariate central limit theorems; outer bounds must handle the independence of the two encoders, which is where existing converses lose.

The catalog entry `mac-deterministic-maximal-error-capacity` asks about the first-order capacity region of the DM-MAC under maximal error, which is itself open; the present problem assumes average error. The catalog entry `mac-error-exponent` asks for the error-exponent counterpart of the same question.

**Related questions.** (i) The same problem for a general two-user DM-MAC, e.g. the binary adder MAC $Y = X_1 + X_2$. (ii) Determine whether constant-composition (DM-MAC) or spherical-shell (Gaussian MAC) ensembles, with or without time sharing, are second-order optimal.

## What is known

- **Inner bounds.** Tan and Kosut (2014) and MolavianJazi and Laneman (2015) derived inner bounds on $\mathcal{L}(\varepsilon)$ using multivariate central limit theorems for functions on spherical shells (Gaussian MAC) and constant-composition ensembles (DM-MAC). Spherical-shell codebooks achieve strictly smaller dispersion than i.i.d. Gaussian inputs.
- **Degraded message sets.** Scarlett and Tan (2015) established matching second-order rates for the Gaussian MAC with degraded message sets.
- **Time sharing.** Haim, Kochman and Erez (2012) showed that without a common time-sharing variable, naive inner bounds can be beaten at non-corner boundary points via power-sharing / time-sharing optimization.
- **Converses.** Kosut (2022) derived refined second-order converse bounds for the Gaussian MAC.
- **Open gap.** For both the general two-user DM-MAC (e.g. the binary adder MAC) and the Gaussian MAC with independent messages, no matching second-order converse closes the gap to the MolavianJazi–Laneman / Tan–Kosut inner bounds, especially along the sum-rate face and at the two corner points (curated source, 2026).
- **Pitfalls.** Independent i.i.d. Gaussian codebooks are not optimal for Gaussian MAC dispersion; spherical-shell codebooks strictly outperform them, as in the point-to-point AWGN channel. Average and maximal error must be distinguished: under maximal error even the first-order capacity region of the DM-MAC is open (`mac-deterministic-maximal-error-capacity`) (curated source).

## References

- E. MolavianJazi and J. N. Laneman, "A second-order achievable rate region for Gaussian multi-access channels via a central limit theorem for functions," *IEEE Trans. Inf. Theory*, 2015.
- V. Y. F. Tan and O. Kosut, "On the dispersions of three network information theory problems," *IEEE Trans. Inf. Theory*, 2014.
- J. Scarlett and V. Y. F. Tan, "Second-order asymptotics for the Gaussian MAC with degraded message sets," *IEEE Trans. Inf. Theory*, 2015.
- O. Kosut, "Second-order asymptotics for the Gaussian MAC" / finite-blocklength multiuser bounds, 2022.
