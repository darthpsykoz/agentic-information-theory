---
id: fading-bc-no-csit
title: Capacity Region of the Two-User Fading Broadcast Channel Without Transmitter Channel Knowledge
summary: A transmitter sends separate messages to two users over fading wireless links whose gains only the receivers know. When the two fading laws have different shapes, neither user is a degraded version of the other, and even the single-antenna two-user capacity region is unknown.
status: attempted
category: network-info-theory
posed_by: Daniela Tuninetti and Shlomo Shamai
posed_year: 2004
tags: [network-information-theory, broadcast-channel, fading-channel, csit, degraded-broadcast, superposition-coding]
lean_status: pending
---

## Statement

In the two-user single-antenna **fast-fading broadcast channel** with receiver channel knowledge only, receiver
$k \in \{1, 2\}$ observes
$$
Y_{k,i} = H_{k,i} X_i + Z_{k,i}, \qquad i = 1, \dots, n,
$$
where $X_i \in \mathbb C$ satisfies $\frac1n \sum_{i=1}^n \mathbb E|X_i|^2 \le P$, the noises $Z_{k,i} \sim \mathcal{CN}(0,1)$ are
i.i.d., and the fading coefficients $H_{k,i}$ are i.i.d. over time with law $\mu_k$, independent of the noises and of the
input. Receiver $k$ knows its own fading sequence $H_k^n$ (perfect CSIR); the transmitter knows neither fading sequence
(no CSIT). The transmitter sends independent messages $M_1, M_2$, and receiver $k$ decodes $M_k$ from $(Y_k^n, H_k^n)$. Let
$\mathcal C(\mu_1, \mu_2, P)$ be the capacity region.

**Problem.** Determine $\mathcal C(\mu_1, \mu_2, P)$ for the canonical non-degraded instance in which receiver 1 has a
non-fading channel ($H_1 \equiv 1$, AWGN of SNR $P$) and receiver 2 has Rayleigh fading of the same average SNR
($H_2 \sim \mathcal{CN}(0, 1)$), as a single-letter expression evaluable to arbitrary precision, for at least one $P > 0$.

## Background

Without transmitter channel knowledge, a fading broadcast channel is not necessarily degraded. If the two users have
statistically identical fading, time-sharing is optimal. If their fading laws are stochastically ordered, the channel is
stochastically degraded and superposition coding is optimal, although the optimal input distribution is not known. When
the fading laws have different shapes, e.g. a Gaussian link against a Rayleigh link of equal average SNR, neither user is
degraded with respect to the other, and the problem becomes an instance of the general broadcast channel (catalog entry
`broadcast-channel`) for which no capacity theorem applies. The compound (finite-state, block-constant) MISO version
is the catalog entry `compound-miso-bc-finite-state`.

A second line of work asks what *delayed* transmitter channel knowledge buys. Maddah-Ali and Tse (2012) showed that even
completely stale CSIT increases the degrees of freedom of the MISO broadcast channel.

**Related questions.**
- For stochastically ordered Rayleigh fading with unequal average SNRs and CSIR only, determine the optimal input
  distribution for superposition coding, in particular whether Gaussian inputs are optimal.
- **Delayed CSIT.** For the $M \ge 2$ antenna MISO/MIMO broadcast channel in which the transmitter learns the fading
  with one slot of delay, determine the finite-SNR capacity region, and the delayed-CSIT DoF region for $K \ge 3$ users
  with $M < K$ antennas.

## What is known

- **Identical fading.** For statistically identical fading and no CSIT, both users share the same marginal law, so TDMA
  achieves the simplex capacity region $R_1 + R_2 \le C$ (source entry).
- **Stochastically ordered Rayleigh fading.** For Rayleigh fading with different average SNRs and CSIR only, superposition
  coding gives a single-letter characterization, but the optimal input distribution is unknown and is known only to
  within a constant gap (Tse–Yates 2012).
- **Non-degraded fading.** Once fading laws differ in shape (e.g. Rayleigh against AWGN or Ricean of equal SNR),
  stochastic degradedness fails and even the two-user single-antenna capacity region is unknown (Tuninetti–Shamai 2004).
- **Delayed CSIT, DoF.** For the $M = 2$, $K = 2$ MISO broadcast channel, stale CSIT raises the sum DoF from $1$ to $4/3$,
  and to $K / (1 + 1/2 + \dots + 1/K)$ for $M \ge K$ (Maddah-Ali–Tse 2012). Vaze and Varanasi (2011, arXiv:1101.0306)
  solved the delayed-CSIT DoF region of the general two-user MIMO broadcast channel. Mixed and correlated CSIT were studied
  by Gou–Jafar (2012), Yang–Kobayashi–Gesbert–Yi (2013) and Chen–Elia (2013).
- **Open.** The exact capacity region of the two-user single-antenna non-degraded fading broadcast channel with no CSIT
  (e.g. AWGN of SNR $P$ against Rayleigh of average SNR $P$), the optimal input even in the stochastically degraded
  Rayleigh case, the finite-SNR delayed-CSIT capacity region, and the delayed-CSIT DoF region for $K \ge 3$ users with
  $M < K$ are all open (source entry).
- **Pitfalls.** Do not use degraded-broadcast superposition optimality when the fading laws have different shapes: for
  AWGN against Rayleigh at equal SNR, neither receiver dominates in the less-noisy or more-capable order. Do not assume
  Gaussian inputs are proved optimal for unequal-SNR Rayleigh fading with CSIR only (Tse–Yates 2012).

## References

- D. Tuninetti and S. Shamai, "Fading Gaussian broadcast channels with state information at the receivers," DIMACS Series in Discrete Mathematics and Theoretical Computer Science, vol. 66, 2004.
- D. N. C. Tse and R. D. Yates, "Fading broadcast channels with state information at the receivers," IEEE Trans. Inf. Theory, 2012.
- M. A. Maddah-Ali and D. Tse, "Completely stale transmitter channel state information is still very useful," IEEE Trans. Inf. Theory, 2012.
- J. Vaze and M. K. Varanasi, "The degrees of freedom regions of two-user and certain three-user MIMO broadcast channels with delayed CSIT," Proc. IEEE ISIT, 2011, arXiv:1101.0306.
