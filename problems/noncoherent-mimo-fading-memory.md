---
id: noncoherent-mimo-fading-memory
title: High-SNR Capacity of the Noncoherent MIMO Fading Channel with Memory
summary: In a multi-antenna wireless channel the fading gains drift over time and nobody knows them. How fast does capacity grow with power? For one antenna the growth rate is given by the zeros of the fading spectrum, but with several transmit and more receive antennas it is unknown.
status: attempted
category: channel-capacity
posed_by: Amos Lapidoth; Tobias Koch and Amos Lapidoth
posed_year: 2005
tags: [channel-capacity, fading-channel, noncoherent, mimo, high-snr, pre-log, fading-number]
lean_status: pending
---

## Statement

Fix integers $n_R > n_T \ge 2$. Consider the discrete-time noncoherent MIMO flat-fading channel
$$Y_k = H_k X_k + Z_k, \qquad k \in \mathbb{Z},$$
with input $X_k \in \mathbb{C}^{n_T}$, output $Y_k \in \mathbb{C}^{n_R}$, and the following
assumptions.
- The $n_R n_T$ entries of $H_k \in \mathbb{C}^{n_R \times n_T}$ are independent, identically
  distributed, stationary, circularly symmetric, zero-mean, unit-variance complex Gaussian
  processes in $k$, each with spectral distribution function $F$ on $[-1/2, 1/2]$. Write $F'$ for
  the density of the absolutely continuous part of $F$.
- $Z_k$ is i.i.d. $\mathcal{CN}(0, I_{n_R})$, independent of $(H_k)$.
- Neither transmitter nor receiver knows the realization of $(H_k)$; both know $F$.
- The input satisfies the average power constraint $\frac{1}{n}\sum_{k=1}^n
  \mathbb{E}\big[\|X_k\|_2^2\big] \le P$.

Let $C(P)$ be the capacity in nats per channel use, and define the **pre-log**
$$\Pi(n_T, n_R, F) := \lim_{P \to \infty} \frac{C(P)}{\log P}.$$

**Problem.** Determine $\Pi(n_T, n_R, F)$ in closed form, for $n_R > n_T \ge 2$, when the fading is
**non-regular** because $F'$ vanishes on a subset of $[-1/2, 1/2]$ of positive Lebesgue measure. (For
single-antenna links the answer is the Lebesgue measure of $\{\lambda : F'(\lambda) = 0\}$;
Lapidoth 2005.) An answer is a formula for $\Pi$ in terms of $n_T$, $n_R$ and $F$, with a proof.

## Background

Wireless channels are typically noncoherent: the fading gains are random, vary with time, and must
be learned from the received signal itself. At high SNR the behaviour of capacity depends sharply
on how predictable the fading is. If the fading process is *regular* (its present cannot be
predicted exactly from its past, i.e. $\int \log F'(\lambda)\, d\lambda > -\infty$), capacity grows
only double-logarithmically, $C(P) = \log\log P + \chi + o(1)$, where $\chi$ is the *fading number*.
If the fading is *non-regular*, for example with a bandlimited Doppler spectrum, capacity grows
logarithmically, with pre-log $\Pi$. Lapidoth (2005) settled the single-antenna pre-log for
stationary Gaussian fading. For multiple antennas, Zheng and Tse (2002) solved the pre-log of the
block-fading model, where the channel is constant over blocks of length $T$, but that model is not
a stationary process with a spectral density, and its pre-log does not directly give the answer for
continuous memory.

**Related questions.**
- *Fading number.* For regular fading ($F'(\lambda) > 0$ continuous), determine the fading number
  $\chi(n_T, n_R, F) = \lim_{P \to \infty} \{C(P) - \log\log P\}$ in closed form for
  $n_R > n_T \ge 2$.
- The memoryless noncoherent fading channel is a different problem (no memory, and only the input
  distribution structure is at stake).

## What is known

- **Memoryless fading.** The exact fading number is known for SIMO ($n_T = 1$), MISO
  ($n_R = 1$) and $n_T \ge n_R$, and capacity grows as $\log\log P$ (Lapidoth–Moser 2003;
  Moser 2009).
- **Stationary SISO fading with memory.** The pre-log is
  $\Pi = \mu(\{\lambda : F'(\lambda) = 0\})$, the Lebesgue measure of the set of spectral zeros
  (Lapidoth 2005).
- **Some multi-antenna cases with memory.** Koch and Lapidoth (2013) determined the pre-log or the
  fading number for several asymmetric and regular MISO and SIMO cases.
- **Stationary single-band fading.** Suppose $F$ is absolutely continuous and its density is
  positive almost everywhere on one interval of width $b\in(0,1)$ and zero elsewhere.
  An [independently refereed argument (Claims 6–7)](../attempts/noncoherent-mimo-fading-memory/2026-12-13-claude-opus-5-5-referee-stationary-transfer.md)
  gives $\Pi=\min\{1,n_R(1-b)\}$ for SIMO. For $(n_T,n_R,b)=(2,3,1/6)$ it gives $\Pi=2$,
  contradicting the prediction $4/3$ of [Salim–Slock (PIMRC 2008, Thm. 1)](https://www.eurecom.fr/fr/publication/2650).
- **Block fading.** For piecewise-constant block fading with coherence time $T$, the pre-log is
  $M^*(1 - M^*/T)$ with $M^* = \min\{n_T, n_R, \lfloor T/2 \rfloor\}$ (Zheng–Tse 2002).
- **Open.** For general stationary correlated MIMO fading with $n_R > n_T \ge 2$, closed forms for
  the fading number $\chi(n_T, n_R, F)$ (regular case) and for the pre-log $\Pi(n_T, n_R, F)$ when
  $F'$ vanishes on a set of positive measure are open (curated list, citing the works above).
- **Pitfalls.** Regular and non-regular fading processes have completely different high-SNR
  scaling ($\log\log P$ versus $\Pi \log P$). Results for piecewise-constant block fading
  (Zheng–Tse 2002) do not directly yield the pre-log of stationary bandlimited Gaussian processes.

## References

- L. Zheng and D. N. C. Tse, "Communication on the Grassmann manifold: A geometric approach to the
  noncoherent multiple-antenna channel," IEEE Trans. Inf. Theory, 2002.
- A. Lapidoth and S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna
  systems on flat-fading channels," IEEE Trans. Inf. Theory, 2003.
- A. Lapidoth, "On the asymptotic capacity of stationary Gaussian fading channels," IEEE Trans.
  Inf. Theory, 2005.
- T. Koch and A. Lapidoth, "On the capacity of noncoherent fading channels with memory," IEEE
  Trans. Inf. Theory, 2013.
