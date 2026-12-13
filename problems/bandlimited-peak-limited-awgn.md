---
id: bandlimited-peak-limited-awgn
title: Capacity of the Bandlimited Continuous-Time Gaussian Channel with a Pointwise Peak Constraint
summary: A waveform limited to a frequency band must also never exceed a fixed amplitude, and is sent through white Gaussian noise. What is the capacity? Even its high signal-to-noise behaviour is unknown up to an additive constant, because the peak limit couples all samples of the waveform.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon
posed_year: 1948
tags: [channel-capacity, gaussian-channel, continuous-time, bandlimited, peak-power, amplitude-constraint]
lean_status: pending
---

## Statement

A real continuous-time input waveform $X(t)$, $t \in \mathbb{R}$, is **strictly bandlimited** to
$[-W, W]$ (its Fourier transform vanishes outside $[-W, W]$) and satisfies the **pointwise peak
constraint** $|X(t)| \le A$ for all $t \in \mathbb{R}$. It is sent over the additive white Gaussian
noise channel $Y(t) = X(t) + Z(t)$, where $Z$ has two-sided power spectral density $N_0/2$. Let
$C(W, A, N_0)$ be the capacity in bits per second. (An optional average power constraint
$\mathbb{E}[X(t)^2] \le P$ gives a variant.)

By scaling, $C(W, A, N_0) = W\, f(\mathsf{snr})$ with $\mathsf{snr} = A^2/(N_0 W)$, for a function
$f : (0, \infty) \to (0, \infty)$.

**Problem.** Determine $f$. As a concrete target, determine the high-SNR constant: decide whether
$$c := \lim_{\mathsf{snr} \to \infty} \big( f(\mathsf{snr}) - \log_2 \mathsf{snr} \big)$$
exists, and if so find its value. Equivalently, $C(W, A, N_0) = W \log_2\!\big(A^2/(N_0 W)\big) +
cW + o(W)$ as $A \to \infty$.

Making the operational definition precise (codewords that are strictly bandlimited yet
essentially time-limited, with the peak constraint holding for all $t$) is part of the modelling
and must be fixed by any answer.

## Background

Without a peak constraint, Shannon (1949) gave the capacity $W \log_2(1 + P/(N_0 W))$ of the
bandlimited Gaussian channel under an average power constraint. Shannon's 1948 paper already
treated a peak power limitation for bandlimited white noise and gave only bounds. Peak limits are
the practical constraint in amplifiers and optical modulators, so the question has stayed relevant.

The difficulty is that a strictly bandlimited signal is determined by its Nyquist samples,
$X(t) = \sum_k X_k \operatorname{sinc}(2Wt - k)$, and the pointwise bound $|X(t)| \le A$ couples all
samples through an infinite-dimensional $\ell_\infty$ envelope constraint: samples with
$|X_k| = A$ can produce large inter-sample overshoots unless the samples are correlated. The
discrete-time amplitude-constrained channel (Smith 1971; see the catalog entry
`amplitude-constrained-awgn-support`) only constrains the sample values, so it gives an upper bound
rather than the answer.

**Related questions.** The exact capacity with both peak and average power constraints; the exact
gain of faster-than-Nyquist signalling with bandlimited discrete constellations.

## What is known

- **No peak constraint.** $C = W \log_2(1 + P/(N_0 W))$ (Shannon 1949).
- **Lower bounds.** Achievable rates from oversampled or faster-than-Nyquist signalling and
  constrained pulse shapes (Shamai–Bar-David 1995; Rusek–Anderson 2009).
- **Upper bounds.** Relaxing $|X(t)| \le A$ to discrete-time peak constraints $|X_k| \le A$ at
  Nyquist or oversampled instants gives upper bounds via the discrete-time peak-limited channel
  (Smith 1971; McKellips 2004).
- **Gap.** For every $\mathsf{snr} > 0$ a substantial gap persists between achievable
  continuous-time peak-limited bandlimited rates and the discrete-sampling upper bounds; even the
  high-SNR constant $c$ is unknown (curated list, citing the works above).
- **Pitfalls.** Enforcing $|X_k| \le A$ only at the Nyquist instants $t = k/(2W)$ does not enforce
  $|X(t)| \le A$ for all $t$ (inter-sample peaks diverge logarithmically), so the discrete-time
  peak-limited capacity is only an upper bound and is not achievable.

## References

- C. E. Shannon, "A mathematical theory of communication," Bell Syst. Tech. J., 1948.
- C. E. Shannon, "Communication in the presence of noise," Proc. IRE, 1949.
- J. G. Smith, "The information capacity of amplitude- and variance-constrained scalar Gaussian
  channels," Inform. Control, 1971.
- S. Shamai (Shitz) and I. Bar-David, "The capacity of average and peak-power-limited quadrature
  Gaussian channels," IEEE Trans. Inf. Theory, 1995.
- F. Rusek and J. B. Anderson, "Constrained capacities for faster-than-Nyquist signaling,"
  IEEE Trans. Inf. Theory, 2009.
- A. J. McKellips, "Simple tight bounds on capacity for the peak-limited discrete-time channel,"
  IEEE ISIT, 2004.
