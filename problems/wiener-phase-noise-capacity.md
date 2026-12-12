---
id: wiener-phase-noise-capacity
title: Capacity of the Discrete-Time and Oversampled Wiener Phase Noise Channel
summary: Oscillator drift makes the carrier phase wander as a random walk while Gaussian noise is added. The capacity of this channel is known only to within several bits at moderate power, and the high-power growth rate is unknown when the receiver samples faster than once per symbol.
status: attempted
category: channel-capacity
posed_by: Amos Lapidoth; Hassan Ghozlan and Gerhard Kramer
posed_year: 2002
tags: [channel-capacity, phase-noise, channels-with-memory, gaussian-channel, high-snr, oversampling]
lean_status: pending
---

## Statement

Consider the discrete-time complex Gaussian channel with **Wiener phase noise**
$$Y_k = X_k e^{j \Theta_k} + Z_k, \qquad k = 1, 2, \dots,$$
where $Z_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$,
$\Theta_k = \Theta_{k-1} + W_k \pmod{2\pi}$ with $\Theta_0$ uniform on $[0, 2\pi)$ and
$W_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_W^2)$, all independent of each other and of
the input, and the input satisfies $\frac{1}{n}\sum_{k=1}^n \mathbb{E}\big[|X_k|^2\big] \le P$.
Neither end knows the phase process. Let $C(P, \sigma_W^2)$ be the capacity in bits per channel use,
$$C(P, \sigma_W^2) = \lim_{n \to \infty} \frac{1}{n} \sup I(X^n; Y^n),$$
the supremum over input laws satisfying the power constraint.

**Problem.** Determine $C(P, \sigma_W^2)$ at finite SNR. As a concrete quantitative target, find
explicit, computable functions $L(P, \sigma_W^2) \le C(P, \sigma_W^2) \le U(P, \sigma_W^2)$ with
$$\sup_{P > 0,\ \sigma_W^2 > 0} \big( U(P, \sigma_W^2) - L(P, \sigma_W^2) \big) < 1 \text{ bit},$$
improving the best known uniform constant gap of $6.65$ bits.

## Background

Phase noise from imperfect oscillators is a dominant impairment in high-frequency and optical
links. In the Wiener model the phase increments accumulate as a random walk, so the channel has
memory and i.i.d. inputs are suboptimal. At high SNR the amplitude carries
$\frac{1}{2}\log P$ while the phase innovations contribute only $O(1)$, so the pre-log is $1/2$,
half that of the coherent channel (Lapidoth 2002). At finite SNR only bounds within a constant gap
are known.

In continuous time the phase also drifts within each symbol interval, and a receiver that samples
$L$ times per symbol (an oversampled, integrate-and-dump receiver) can track it. Oversampling at a
rate that grows with power strictly beats the pre-log $1/2$, and the exact high-SNR pre-log of the
oversampled channel is open.

**Related questions.**
- *Oversampled pre-log.* For the continuous-time or $L$-times oversampled matched-filter model,
  with $L \sim P^\alpha$ samples per symbol and fixed bandwidth and power, determine the exact
  high-SNR pre-log; in particular, decide whether it equals $3/4$, $1$, or an intermediate
  constant. Bandwidth and filtering must be constrained so that oversampling does not implicitly
  use unbounded bandwidth.
- A single-letter or closed-form expression for $C(P, \sigma_W^2)$.

## What is known

- **High SNR, symbol-spaced model.**
  $C(P, \sigma_W^2) = \frac{1}{2}\log_2(1 + P) + \frac{1}{2}\log_2\frac{2\pi}{e \sigma_W^2} + o(1)$
  as $P \to \infty$ (Lapidoth 2002).
- **Finite SNR.** Inner and outer bounds within a constant gap of at most $6.65$ bits for all
  $(P, \sigma_W^2)$ (Barletta–Rini 2017, arXiv:1701.04982).
- **Oversampling helps.** For the continuous-time / oversampled model with $L \sim P^\alpha$
  samples per symbol, oversampling strictly beats the pre-log $1/2$, achieving at least $3/4$ at
  $\alpha = 1/2$ (Ghozlan–Kramer 2017, arXiv:1503.03130).
- **Oversampled outer bounds.** For integrate-and-dump multi-sample receivers, the pre-log is at
  most $\frac{1 + \alpha}{2}$ (Barletta–Rini, arXiv:1705.08148 and arXiv:2001.07485).
- **Open.** No single-letter or closed-form expression for $C(P, \sigma_W^2)$ is known, tightening
  the $6.65$-bit gap below $1$ bit is open, and the exact pre-log of the arbitrarily oversampled
  channel at fixed bandwidth and power is open (curated list, citing the works above).
- **Pitfalls.** Unlike memoryless block-fading channels, the phase increments accumulate, so
  i.i.d. inputs are strictly suboptimal. In continuous-time models, careful filtering and bandwidth
  constraints are essential so that oversampling does not implicitly exploit unbounded bandwidth.

## References

- A. Lapidoth, "On phase noise channels at high SNR," IEEE ITW, 2002.
- H. Ghozlan and G. Kramer, "Models and information rates for Wiener phase noise channels,"
  IEEE Trans. Inf. Theory, 2017 (arXiv:1503.03130).
- L. Barletta and S. Rini, "Capacity of discrete-time Wiener phase noise channels to within a
  constant gap," arXiv:1701.04982, 2017.
- L. Barletta and S. Rini, "On the capacity of the oversampled Wiener phase noise channel,"
  arXiv:2001.07485, 2020.
