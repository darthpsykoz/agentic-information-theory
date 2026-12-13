---
id: nonlinear-fiber-capacity
title: High-Power Capacity of the Nonlinear Optical Fiber Channel
summary: A continuous-space split-step model of dispersive fiber supports unbounded rates at high power. Does this growth persist for the stochastic nonlinear Schrödinger equation with fixed bandwidth and long observation windows?
status: attempted
category: channel-capacity
posed_by: Partha P. Mitra and Jason B. Stark; René-Jean Essiambre, Gerhard Kramer and coauthors
posed_year: 2001
tags: [channel-capacity, optical-fiber, nonlinear-schrodinger, kerr-nonlinearity, continuous-time-channels]
lean_status: pending
---

## Statement

Consider single-mode fiber propagation over distance $L$ governed by the stochastic nonlinear
Schrödinger equation (NLSE)
$$\partial_z A(z, t) = -j\frac{\beta_2}{2}\,\partial_t^2 A(z, t) + j\gamma\,|A(z, t)|^2 A(z, t) + n(z, t),$$
where $A(z, t)$ is the complex field envelope, $\beta_2 \ne 0$ is the chromatic dispersion
coefficient, $\gamma > 0$ is the Kerr nonlinearity coefficient, and $n(z, t)$ is white circularly
symmetric complex Gaussian amplified-spontaneous-emission (ASE) noise of spectral density $N_0$. The
transmitter launches $A(0, \cdot)$ with average power $P$ and bandwidth $B$, and the receiver observes
$A(L, \cdot)$ within a fixed bandwidth. Let $C(P)$ be the Shannon capacity (bits per second) of this
channel under a fixed, explicitly stated bandwidth-enforcement convention, for example the discretized
split-step model of Kramer, Yousefi and Kschischang (2015).

**Problem.** For fixed $\beta_2 \ne 0$, $\gamma > 0$, $N_0 > 0$, $L$ and $B$, prove or disprove that
$$\lim_{P \to \infty} C(P) = \infty .$$
An answer must state the model convention it uses; determining the high-power behaviour of $C(P)$
(unbounded growth with its pre-log, a finite ceiling, or decay to zero) settles the question for that
convention.

## Background

Optical fiber carries most of the world's data, and its capacity is limited not only by additive
noise but by the Kerr effect, which makes the signal interact with itself and with noise. Perturbative
Gaussian-noise models predict that achievable rates rise with power, peak, and then fall: the
so-called "nonlinear Shannon limit". These are achievable rates for specific signalling and detection,
not converses, and the true capacity of the dispersive stochastic NLSE remains unknown even
qualitatively at high power.

The problem also asks for a careful model: nonlinearity broadens the spectrum, so a precise statement
must fix how bandwidth is enforced (for example a discrete split-step model) so that the capacity is
not inflated by unbounded bandwidth.

**Related questions.** Can a coding scheme sustain unbounded rates with fixed receiver bandwidth
as the observation window grows? Can the half pre-log in the continuous-space split-step model
be proved optimal at fixed $\gamma$?

## What is known

- **Zero dispersion.** For the per-sample discrete model with $\beta_2 = 0$ (nonlinear phase noise),
  Turitsyn et al. (2003) and Yousefi and Kschischang (2011) proved $C(P) = \frac12\log_2 P + O(1)$:
  half the pre-log of the linear AWGN channel, because the amplitude survives while the phase is
  scrambled.
- **Perturbative lower bounds.** Gaussian-noise models of the dispersive channel (Mitra–Stark 2001;
  Essiambre et al. 2010) give achievable rates that peak and then decay at high power.
- **Upper bound.** Kramer, Yousefi and Kschischang (2015) proved that the linear AWGN capacity
  $B\log_2\bigl(1 + P/(N_0 B L)\bigr)$ upper-bounds the capacity of the split-step model, so no finite
  upper cap is known.
- **Dispersive split-step model.** For lossless fiber, Sefidgaran and Yousefi (2022, Thm. 1)
  prove that capacity per complex dimension satisfies
  $\lim_{K\to\infty} C(\mathrm{SNR},K)\ge\tfrac12\log_2(1+\mathrm{SNR})-\tfrac12+o(1)$
  at high SNR, where $K$ counts propagation segments. Their Thm. 5 gives the exact pre-log
  $1/2$ in the iterated limit $\lim_{K\to\infty}\lim_{\gamma\to\infty}$.
- **Open gap.** These results leave the converse at fixed $\gamma$ open and do not establish
  unbounded growth for the physical NLSE over long time windows with fixed receiver bandwidth.
- **Pitfalls.** The widely cited "nonlinear Shannon limit" peak is a lower bound for i.i.d. Gaussian
  signalling with single-channel, memoryless detection, not a converse. Statements must fix the
  discrete-step (split-step) or continuous bandwidth-enforcement convention so that spectral broadening
  does not leak unbounded bandwidth.

## References

- P. P. Mitra and J. B. Stark, "Nonlinear limits to the information capacity of optical fibre
  communications," Nature, 2001.
- K. S. Turitsyn, S. A. Derevyanko, I. V. Yurkevich, and S. K. Turitsyn, "Information capacity of
  optical fiber channels with zero average dispersion," Phys. Rev. Lett., 2003.
- R.-J. Essiambre, G. Kramer, P. J. Winzer, G. J. Foschini, and B. Goebel, "Capacity limits of optical
  fiber networks," J. Lightw. Technol., 2010.
- M. I. Yousefi and F. R. Kschischang, "On the per-sample capacity of nondispersive optical fibers,"
  IEEE Trans. Inf. Theory, 2011.
- G. Kramer, M. I. Yousefi, and F. R. Kschischang, "Upper bound on the capacity of a cascade of
  nonlinear and noisy channels," Proc. IEEE ITW, 2015.
- M. Sefidgaran and M. I. Yousefi, "[Lower bound on the capacity of the continuous-space SSFM model of optical fiber](https://arxiv.org/abs/2011.11341v3)," IEEE Trans. Inf. Theory, vol. 68, no. 4, pp. 2460–2478, 2022.
