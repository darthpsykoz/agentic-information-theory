---
id: gaussian-x-channel-capacity
title: Capacity Region of the Two-User Gaussian X-Channel at Finite SNR
summary: Two transmitters each send a separate message to each of two receivers over a Gaussian channel. Interference alignment gives four-thirds degrees of freedom at high SNR, but the exact capacity region, even the symmetric sum capacity at a fixed SNR, is unknown.
status: attempted
category: network-info-theory
posed_by: Syed A. Jafar and Shlomo Shamai; Mohammad Ali Maddah-Ali, Abolfazl S. Motahari and Amir K. Khandani
posed_year: 2008
tags: [network-information-theory, x-channel, interference-alignment, degrees-of-freedom, gaussian, constant-gap]
lean_status: pending
---

## Statement

The real constant-coefficient two-user Gaussian X-channel has two transmitters and two receivers,
$$
Y_j = h_{j1} X_1 + h_{j2} X_2 + Z_j, \qquad j = 1, 2,
$$
with channel matrix $H = (h_{ji}) \in \mathbb R^{2 \times 2}$, independent noises
$Z_j \stackrel{\text{i.i.d.}}{\sim} \mathcal N(0, 1)$ (i.i.d. over time), and average power constraints
$\frac1n \sum_{t=1}^n X_{i,t}^2 \le P_i$. There are four independent messages $M_{ij}$, $i, j \in \{1,2\}$:
$M_{ij}$ is known only at transmitter $i$ and must be decoded, with vanishing error probability, at
receiver $j$. Let $\mathcal C_{\mathrm X}(H, P_1, P_2) \subseteq \mathbb R_{\ge 0}^4$ be the capacity region of
rate tuples $(R_{11}, R_{12}, R_{21}, R_{22})$, and
$C_{\Sigma}(H, P_1, P_2) = \max \{ \sum_{i,j} R_{ij} : (R_{ij}) \in \mathcal C_{\mathrm X} \}$ its sum capacity.

**Problem.** Determine $\mathcal C_{\mathrm X}(H, P_1, P_2)$. The first concrete target is the sum capacity of the
symmetric channel $h_{11} = h_{22} = 1$, $h_{12} = h_{21} = \alpha$, $P_1 = P_2 = P$: give a closed form, a
computable single-letter expression, or matching upper and lower bounds for $C_\Sigma(\alpha, P)$ at some
fixed $\alpha \in (0,1)$ and $P > 0$ (e.g. $\alpha = 1/2$, $P = 10$).

## Background

The X-channel is the two-transmitter, two-receiver network in which every transmitter has a message for every
receiver. It contains the two-user interference channel (catalog entry `gaussian-interference-channel`), the
two-user multiple-access channel, and the two-user broadcast channel as special cases. Jafar and Shamai (2008)
and Maddah-Ali, Motahari and Khandani (2008) showed that it has $4/3$ sum degrees of freedom, strictly more than
the one degree of freedom of either the two-user interference channel or the two-user broadcast channel with a
single antenna at each node. The X-channel was the first network in which interference alignment was shown to
be necessary: on a three-dimensional signal space each receiver sees a two-dimensional desired signal and a
one-dimensional, aligned interference signal.

Finite-SNR results are much harder. For constant real channels, alignment must be done on the signal scale
(real interference alignment, lattices), and its performance depends on number-theoretic properties of the
channel gains. The same obstruction blocks the $K \ge 3$ interference channel (catalog entry
`k-user-gaussian-interference-channel`).

**Related questions.**
- A universal constant-gap approximation: an explicit region $\mathcal R(H, P_1, P_2)$ and an absolute constant
  $c$ with $\mathcal R \subseteq \mathcal C_{\mathrm X} \subseteq \mathcal R + [0, c]^4$ for every $H$ and all powers.
- The capacity region of the general discrete memoryless X-channel, which is completely open.

## What is known

- **Degrees of freedom.** For time- or frequency-varying complex channels, and for almost all real constant
  channels via real alignment, the sum degrees of freedom are $4/3$ (Jafar–Shamai 2008; Maddah-Ali–Motahari–Khandani 2008).
  This exceeds the value $1$ of the two-user interference and broadcast channels.
- **Generalized degrees of freedom.** Huang, Cadambe and Jafar (2012) characterized the GDoF of the symmetric
  Gaussian X-channel across all interference-exponent regimes.
- **Finite SNR.** Niesen and Maddah-Ali (2013) obtained constant-gap capacity approximations only away from
  rational channel-ratio singularities.
- **Open.** Even for the symmetric constant scalar channel ($h_{11} = h_{22} = 1$, $h_{12} = h_{21} = \alpha$,
  $P_1 = P_2 = P$, e.g. $\alpha = 1/2$, $P = 10$), both the exact sum capacity and a uniform constant-gap
  characterization independent of $(\alpha, P)$ are open (source entry).
- **Pitfalls.** Unlike the two-user interference channel, treating interference as noise or pure Han–Kobayashi
  coding cannot even achieve the right DoF ($4/3$). Asymmetric interference alignment, either over three symbol
  extensions (a two-dimensional desired space and a one-dimensional aligned interference space) or by real
  alignment, is essential (Jafar–Shamai 2008; Maddah-Ali–Motahari–Khandani 2008).

## References

- S. A. Jafar and S. Shamai, "Degrees of freedom region of the MIMO X channel," IEEE Trans. Inf. Theory, 2008.
- M. A. Maddah-Ali, A. S. Motahari, and A. K. Khandani, "Communication over MIMO X channels: Interference alignment, decomposition, and performance analysis," IEEE Trans. Inf. Theory, 2008.
- C. Huang, V. R. Cadambe, and S. A. Jafar, "Interference alignment and the generalized degrees of freedom of the X channel," IEEE Trans. Inf. Theory, 2012.
- U. Niesen and M. A. Maddah-Ali, "Interference alignment: From degrees of freedom to constant-gap capacity approximations," IEEE Trans. Inf. Theory, 2013.
