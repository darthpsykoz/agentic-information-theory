---
id: gaussian-bc-feedback-capacity-region
title: Full Capacity Region of the Two-User Gaussian Broadcast Channel with Feedback
summary: A transmitter sends separate messages to two receivers with unequal or correlated Gaussian noise and hears back everything they receive. Feedback enlarges the capacity region unless the channel is physically degraded, but the region's boundary is unknown, and so is whether linear feedback schemes are optimal on it.
status: attempted
category: network-info-theory
posed_by: Lawrence H. Ozarow and S. K. Leung-Yan-Cheong
posed_year: 1984
tags: [network-information-theory, broadcast-channel, feedback, gaussian-channel, linear-feedback, correlated-noise]
lean_status: pending
---

## Statement

The two-user scalar Gaussian broadcast channel (BC) is
$$Y_{1,i} = X_i + Z_{1,i}, \qquad Y_{2,i} = X_i + Z_{2,i},$$
where the pairs $(Z_{1,i}, Z_{2,i})$ are i.i.d. zero-mean jointly Gaussian with variances
$\sigma_1^2, \sigma_2^2 > 0$ and correlation coefficient $\rho \in (-1, 1)$, and the input satisfies
$\frac1n \sum_{i=1}^n \mathbb{E}[X_i^2] \le P$. The transmitter has noiseless causal feedback from both
receivers: $X_i = f_i(M_1, M_2, Y_1^{i-1}, Y_2^{i-1})$, with independent uniform messages. Receiver $k$
decodes $M_k$ from $Y_k^n$, and a rate pair is achievable if the average error probability tends to
$0$. Let $\mathcal{C}_{\mathrm{BC}}^{\mathrm{FB}}(P, \sigma_1^2, \sigma_2^2, \rho)$ be the closure of the
set of achievable rate pairs.

**Problem.** Determine $\mathcal{C}_{\mathrm{BC}}^{\mathrm{FB}}(P, \sigma_1^2, \sigma_2^2, \rho)$ exactly.
The central target is the independent-noise, unequal-SNR case $\rho = 0$, $\sigma_1^2 < \sigma_2^2$:
determine the boundary of the region there, or decide whether it equals the **linear-feedback
capacity region** of Belhadj Amor, Steinberg and Wigger (2015). With gains $h_k = 1/\sigma_k$, that
region is the set of $(R_1, R_2) \ge 0$ such that, for some $P_1 + P_2 = P$ and $r \in [0, 1]$,
$$R_k \le \tfrac12 \log_2\bigl(1 + h_k^2 P_k (1 - r^2)\bigr)\ (k = 1, 2), \qquad
R_1 + R_2 \le \tfrac12 \log_2\bigl(1 + h_1^2 P_1 + h_2^2 P_2 + 2 h_1 h_2 \sqrt{P_1 P_2}\, r\bigr).$$
A proof of equality needs a feedback converse matching this region; a disproof needs a feedback
scheme achieving a rate pair outside it.

## Background

El Gamal (1978) proved that feedback does not enlarge the capacity region of a *physically* degraded
broadcast channel. The Gaussian BC with independent noises is only *stochastically* degraded, and
Ozarow and Leung (1984) showed that feedback then strictly enlarges the region, using a linear
refinement scheme that generalizes Schalkwijk–Kailath. Later schemes, including control-theoretic
(LQG) codes, improved the achievable region, and several outer bounds were derived, but they do not
meet anywhere on the non-trivial boundary.

This entry is about the full region, with asymmetric noise variances and correlated noises. The
catalog entry `gaussian-bc-feedback-sum-capacity` asks the narrower question of the sum capacity of
the symmetric channel with independent noises. See also `dmbc-with-feedback` for the discrete
memoryless case.

## What is known

- **Physically degraded case (El Gamal 1978).** Feedback does not enlarge the capacity region of a
  physically degraded BC.
- **Feedback helps for independent noises (Ozarow–Leung 1984).** For the stochastically degraded
  Gaussian BC with $\rho = 0$, feedback strictly enlarges the capacity region, via a linear LMMSE
  refinement scheme; they also gave an outer bound.
- **Improved inner bounds.** Kramer (2002); the LQG control framework (Ardestanizadeh–Minero–
  Franceschetti 2012); rate-limited feedback schemes that improve on the no-feedback capacity for a
  large class of BCs (Wu–Wigger 2016).
- **Outer bounds.** Ozarow–Leung (1984), Gastpar–Kramer, Bhaskaran (2008), and
  Venkataramanan–Pradhan (2013).
- **Linear-feedback region (Belhadj Amor–Steinberg–Wigger 2015).** The capacity region achievable by
  linear-feedback schemes is given by the single-letter formula in the Statement (by MAC–BC duality).
- **Open gap.** Even for $\rho = 0$ and $\sigma_1^2 < \sigma_2^2$, the whole non-trivial boundary of
  $\mathcal{C}_{\mathrm{BC}}^{\mathrm{FB}}$ lies strictly between the LQG / Ozarow–Leung inner bounds
  and the dependence-balance / genie outer bounds. It is open whether linear-Gaussian feedback schemes
  are optimal on the asymmetric boundary.
- **Pitfalls.** Physical versus stochastic degradedness is critical. Correlated noise with
  $\rho = \sigma_1 / \sigma_2$ makes the channel physically degraded, so feedback gives zero gain,
  whereas $\rho = 0$ gives a strict gain. Never claim that feedback cannot help degraded BCs without
  specifying *physically* degraded.

## References

- A. El Gamal, "The feedback capacity of degraded broadcast channels," IEEE Trans. Inf. Theory, 1978.
- L. H. Ozarow and S. K. Leung-Yan-Cheong, "An achievable region and outer bound for the Gaussian
  broadcast channel with feedback," IEEE Trans. Inf. Theory, 1984.
- E. Ardestanizadeh, P. Minero, and M. Franceschetti, "LQG control approach to Gaussian broadcast
  channels with feedback," IEEE Trans. Inf. Theory, 2012.
- E. Ardestanizadeh, M. Wigger, Y.-H. Kim, and T. Javidi, "Linear-feedback sum-capacity for Gaussian
  multiple access channels," IEEE Trans. Inf. Theory, 2012.
- O. Shayevitz and M. Wigger, "On the capacity of the discrete memoryless broadcast channel with
  feedback," IEEE Trans. Inf. Theory, 2013.
- Y. Wu and M. Wigger, "Coding schemes with rate-limited feedback that improve over the no-feedback
  capacity for a large class of broadcast channels," IEEE Trans. Inf. Theory, 2016.
- S. Belhadj Amor, Y. Steinberg, and M. Wigger, "MIMO MAC-BC duality with linear-feedback coding
  schemes," IEEE Trans. Inf. Theory, 2015 (arXiv:1404.2584).
