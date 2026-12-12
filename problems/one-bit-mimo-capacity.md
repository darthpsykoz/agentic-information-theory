---
id: one-bit-mimo-capacity
title: Capacity of the MIMO Gaussian Channel with 1-Bit Output Quantization
summary: When each receive antenna keeps only the sign of its noisy signal, a single-antenna link is optimally used with two antipodal signals. With two transmit and two receive antennas mixed by a fixed matrix, the capacity and the best set of transmit signals are unknown at moderate power.
status: attempted
category: channel-capacity
posed_by: Jaspreet Singh, Onkar Dabeer and Upamanyu Madhow; Jianhua Mo and Robert W. Heath Jr.
posed_year: 2009
tags: [channel-capacity, gaussian-channel, mimo, quantization, one-bit, discrete-input]
lean_status: pending
---

## Statement

Let $H \in \mathbb{R}^{n_R \times n_T}$ be fixed and known to the receiver (and, optionally, to the
transmitter), and let $P > 0$. The real MIMO channel with **1-bit per-antenna output quantization**
is
$$Y = \operatorname{sgn}(H X + Z) \in \{-1, +1\}^{n_R}, \qquad Z \sim \mathcal{N}(0, I_{n_R}),$$
with $\operatorname{sgn}$ applied componentwise and the input constrained by
$\mathbb{E}\big[\|X\|_2^2\big] \le P$. Its capacity is
$$C(H, P) = \sup_{P_X:\ \mathbb{E}\|X\|_2^2 \le P} I(X; Y).$$

**Problem.** For $n_T = n_R = 2$, determine $C(H, P)$ and the structure (number and geometry of
mass points) of a capacity-achieving input $P_X^\star$, for every $H \in \mathbb{R}^{2 \times 2}$
and every $P > 0$. The curated list's benchmark is a fixed $2 \times 2$ real $H$ at moderate SNR,
$P \in (0.5, 20)$, where neither a closed-form capacity nor the exact optimal constellation is
known.

An answer is a closed-form or finite-dimensional explicit characterization of $C(H, P)$ together
with the optimal constellation, with proof.

## Background

Low-resolution analog-to-digital converters are attractive in wideband and massive-MIMO receivers
because power consumption grows rapidly with resolution. With 1-bit ADCs the receiver sees only
the signs of its noisy observations. For a single real antenna the problem is solved: antipodal
signalling is optimal at all SNR (Singh–Dabeer–Madhow 2009). With several antennas the problem
loses the usual MIMO simplifications. Diagonalizing $H = U\Sigma V^\top$ by a receiver rotation is
not allowed, because $U^\top$ does not commute with the componentwise sign, so the capacity depends
on the left singular vectors of $H$, not only on its singular values.

**Related questions.** General $n_T, n_R \ge 2$; SIMO ($n_T = 1$, $n_R \ge 2$) with non-identical
gains; and 1-bit quantized SISO AWGN with one-tap (2-tap) intersymbol interference.

## What is known

- **Real SISO.** Antipodal BPSK is optimal at all SNR, $C(P) = 1 - H_2(Q(\sqrt{P}))$ bits; for
  $b$-bit quantizers the optimal input has at most $2^b + 1$ mass points (Singh–Dabeer–Madhow 2009).
- **Complex SISO** with independent I/Q 1-bit quantizers: QPSK is optimal at all SNR (curated list).
- **MIMO support bound and limits.** For real MIMO the optimal input needs at most $2^{n_R} + 1$
  mass points. The high-SNR limit equals $\log_2$ of the number of orthants intersected by the
  column space of $H$, and the low-SNR behaviour is $C(P) = \frac{P}{\pi}\|H\|_2^2 + o(P)$ nats, a
  $2/\pi$ ($\approx -1.96$ dB) loss relative to the unquantized channel (Mo–Heath 2015).
- **Lower bounds** for MIMO channels with output quantization and correlated noise
  (Mezghani–Nossek 2012).
- **Open.** For a $2 \times 2$ real $H$ at moderate SNR, for SIMO with non-identical gains, and for
  1-bit quantized 2-tap ISI, no closed-form capacity or exact optimal discrete constellation is
  known; BPSK/QPSK are strictly suboptimal in general (curated list, citing the works above).
- **Pitfalls.** Unlike unquantized MIMO, receiver rotation by $U^\top$ is invalid because the
  componentwise sign does not commute with $U^\top$; the capacity depends on the left singular
  vectors $U$, not just on the singular values $\Sigma$.

## References

- J. Singh, O. Dabeer, and U. Madhow, "On the limits of communication with low-precision
  analog-to-digital conversion at the receiver," IEEE Trans. Commun., 2009.
- A. Mezghani and J. A. Nossek, "Capacity lower bound of MIMO channels with output quantization
  and correlated noise," IEEE ISIT, 2012.
- J. Mo and R. W. Heath Jr., "Capacity analysis of one-bit quantized MIMO systems with transmitter
  channel state information," IEEE Trans. Signal Process., 2015.
