---
id: noncoherent-rayleigh-capacity
title: Capacity and Optimal Input of the Memoryless Noncoherent Rayleigh Fading Channel
summary: When neither side knows the fading gain of a wireless channel, the best input amplitude takes finitely many values. Its high-power capacity growth is known exactly, yet there is no formula at moderate power, and how the number of input values grows with power is unknown.
status: attempted
category: channel-capacity
posed_by: Ibrahim C. Abou-Faycal, Mitchell D. Trott and Shlomo Shamai (Shitz)
posed_year: 2001
tags: [channel-capacity, fading-channel, noncoherent, rayleigh, discrete-input, optimal-input-support]
lean_status: pending
---

## Statement

Consider the discrete-time memoryless noncoherent Rayleigh flat-fading channel
$$
Y_i = H_i X_i + Z_i,
$$
where $H_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$ and $Z_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$ are
independent of each other and of the input, and the realizations of $H_i$ are unknown to both
transmitter and receiver. The input satisfies $\mathbb E[|X_i|^2] \le P$. The capacity is
$$
C(P) = \max_{\mathbb E[|X|^2] \le P} I(X; Y).
$$
Given $X = x$, the output is $\mathcal{CN}(0, 1 + |x|^2)$, so only the input amplitude $|X|$ matters.
Abou-Faycal, Trott and Shamai (2001) proved that the capacity-achieving distribution of $|X|$ is unique
and discrete with finitely many mass points; let $K^*(P)$ be its number of mass points.

**Problem.** Determine the optimal input amplitude law (the number $K^*(P)$ and the locations of its
mass points) and $C(P)$ in closed form at moderate SNR. The formal target is the structural question:
**prove or disprove that $K^*(P)$ is nondecreasing in $P$.** A proof of monotonicity, or an explicit
pair $P_1 < P_2$ with $K^*(P_1) > K^*(P_2)$ (with rigorous verification of optimality), answers it.

## Background

Noncoherent fading channels model wireless links whose gains are not tracked by the receiver. In the
coherent case the Gaussian input $X \sim \mathcal{CN}(0, P)$ is optimal and
$C = \mathbb E[\log(1 + |H|^2 P)]$. Without channel knowledge the picture changes completely: the optimal
input amplitude is discrete, always has an atom at zero, and capacity grows only double-logarithmically
in the SNR. The memoryless Rayleigh model is the simplest member of this family and the reference case
for the structure of capacity-achieving inputs in fading channels.

A different catalog entry, `noncoherent-mimo-fading-memory`, asks for the high-SNR pre-log of
noncoherent MIMO fading channels with memory; `amplitude-constrained-awgn-support` asks the analogous
support-size monotonicity question for the amplitude-constrained AWGN channel without fading.

**Related questions.**
- A closed-form expression for $C(P)$ at any moderate SNR $P > 0$.
- The exact asymptotic growth rate of $K^*(P)$ as $P \to \infty$.
- Tight non-asymptotic bounds on $C(P)$ for $P \in [1, 100]$.
- The same questions with an additional peak constraint $|X_i| \le A$.

## What is known

- **Discrete optimal input.** Under $\mathbb E[|X|^2] \le P$ the unique capacity-achieving input amplitude
  $|X|$ is discrete with finitely many mass points, always including an atom at $0$; a binary input
  $\{0, \sqrt{P/p}\}$ is optimal at low SNR $P \le P_0 \approx 1.0$, with $C(P) = P - O(P^2)$
  (Abou-Faycal–Trott–Shamai 2001).
- **High SNR.** $C(P) = \log\log P - 1 - \gamma + o(1)$, i.e. fading number $\chi = -1 - \gamma$ with $\gamma$
  Euler's constant, via capacity duality (Lapidoth–Moser 2003).
- **Rician generalization.** The structure of the capacity-achieving input for the noncoherent Rician
  fading channel was studied by Gursoy, Poor and Verdú (2005).
- **Open.** No closed form for $C(P)$ is known at any moderate SNR; the growth rate of $K^*(P)$ as
  $P \to \infty$ and the monotonicity of $K^*(P)$ in $P$ are open (source entry).
- **Pitfalls.** Unlike coherent Rayleigh fading, circularly symmetric Gaussian inputs are strictly
  suboptimal in the noncoherent model and lag discrete amplitude constellations.

## References

- I. C. Abou-Faycal, M. D. Trott, and S. Shamai (Shitz), "The capacity of discrete-time memoryless Rayleigh-fading channels," IEEE Trans. Inf. Theory, 2001.
- A. Lapidoth and S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna systems on flat-fading channels," IEEE Trans. Inf. Theory, 2003.
- M. C. Gursoy, H. V. Poor, and S. Verdú, "The noncoherent Rician fading channel — Part I: Structure of the capacity-achieving input," IEEE Trans. Wireless Commun., 2005.
