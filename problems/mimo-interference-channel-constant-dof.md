---
id: mimo-interference-channel-constant-dof
title: Sum Degrees of Freedom of the Constant-Channel K-User MIMO Interference Channel (K ≥ 4)
summary: With K transmitter–receiver pairs using M and N antennas over fixed generic complex channels, how many interference-free streams can be supported at high SNR? The three-user answer is known, but for four or more users with unequal antenna counts the exact value is open.
status: attempted
category: network-info-theory
posed_by: Viveck R. Cadambe and Syed A. Jafar
posed_year: 2008
tags: [network-information-theory, interference-channel, mimo, interference-alignment, degrees-of-freedom]
lean_status: pending
---

## Statement

Fix integers $K \ge 4$ and $M, N \ge 1$. The constant-coefficient complex $K$-user MIMO interference channel has
$$
Y_j = \sum_{i=1}^K H_{ji} X_i + Z_j, \qquad j = 1, \dots, K,
$$
where transmitter $i$ has $M$ antennas, receiver $j$ has $N$ antennas, the matrices $H_{ji} \in \mathbb C^{N \times M}$
are fixed for all channel uses (no time or frequency variation) and known to all nodes,
$Z_j \sim \mathcal{CN}(0, I_N)$ are independent and i.i.d. over time, each transmitter has average power
constraint $P$, and receiver $j$ decodes only the message of transmitter $j$. Let $C_\Sigma(H, P)$ be the sum capacity and
$$
\mathrm{DoF}(H) = \limsup_{P \to \infty} \frac{C_\Sigma(H, P)}{\log P}.
$$
It is a standing assumption that $\mathrm{DoF}(H)$ takes a common value $\mathrm{DoF}_{\mathrm{const}}(K, M, N)$ for
Lebesgue-almost every channel $H = (H_{ji})$; proving or disproving this is part of the problem.

**Problem.** Determine $\mathrm{DoF}_{\mathrm{const}}(K, M, N)$ for all $K \ge 4$ and all $(M, N)$, information-theoretically
(arbitrary, possibly nonlinear, coding). In particular, decide whether it equals the sum DoF of the same network with
time-varying (generic, i.i.d. over time) channel coefficients, or is strictly smaller. Open cases arise among
asymmetric antenna configurations $M \ne N$ (note that $(K, M, N) = (4, 2, 3)$ is *not* open—its sum DoF is $24/5$).

## Background

Cadambe and Jafar (2008) showed that with time-varying channels interference alignment gives every user half of the
interference-free degrees of freedom. With constant channels, alignment must instead use the spatial dimensions
(linear beamforming over the antennas, without symbol extensions) or the signal scale (real or rational alignment).
The answer then depends on the antenna configuration in a subtle way, and it is known completely only for three users.
The single-antenna constant-channel case at finite SNR is the catalog entry `k-user-gaussian-interference-channel`;
this entry asks the high-SNR question for multiple antennas.

**Related questions.**
- The *linear-beamforming* (single-shot, no symbol extension) DoF: for which $(K, M, N, d)$ is linear alignment with
  $d$ streams per user feasible for generic constant channels, in particular for asymmetric $(K, M, N)$ with
  $M/N$ not an integer?

## What is known

- **$K = 3$.** $\mathrm{DoF}(3, M, N)$ is known for all $(M, N)$ (Cadambe–Jafar 2008; Wang–Gou–Jafar 2011), e.g.
  $\frac32 \min\{M, N\}$ when $M = N$, via constant-channel linear alignment and subspace alignment chains.
- **Linear feasibility.** Yetis, Gou, Jafar and Kayran (2010) proposed the properness condition $d(K+1) \le M + N$ for
  linear single-shot beamforming with $d$ streams per user. Bresler, Cartwright and Tse (2014) proved it necessary and
  sufficient for square/symmetric cases, via algebraic geometry (Schubert calculus).
- **Symmetric antennas.** For constant complex channels with $M = N$, Ghasemi, Motahari and Khandani (2014) proved that
  $\frac K2 \min\{M, N\}$ DoF is achievable via rational alignment.
- **Asymmetric antennas.** For $M \ne N$ constant complex channels, Wang, Sun and Jafar
  (2013) studied outer bounds versus constant-channel achievability (note that $(K, M, N) = (4, 2, 3)$ is settled with sum DoF $24/5$, not an open case).
- **Open.** For general asymmetric $(K, M, N)$ with $K \ge 4$ and generic constant complex matrices, whether the
  information-theoretic sum DoF matches the time-varying DoF (Wang–Sun–Jafar 2013) or drops strictly below it is open,
  as is linear-alignment feasibility for non-integer $M/N$ (source entry).
- **Pitfalls.** Distinguish time-varying DoF (where Cadambe–Jafar asymptotic alignment applies) from constant-channel
  complex DoF, and linear-beamforming DoF (bounded by the properness condition $d(K+1) \le M + N$) from nonlinear
  information-theoretic DoF (Yetis–Gou–Jafar–Kayran 2010; Bresler–Cartwright–Tse 2014).

## References

- C. M. Yetis, T. Gou, S. A. Jafar, and A. H. Kayran, "On feasibility of interference alignment in MIMO interference networks," IEEE Trans. Signal Process., 2010.
- C. Wang, T. Gou, and S. A. Jafar, "Subspace alignment chains and the degrees of freedom of the three-user MIMO interference channel," IEEE Trans. Inf. Theory, 2011.
- G. Bresler, D. Cartwright, and D. Tse, "Feasibility of interference alignment for the MIMO interference channel," IEEE Trans. Inf. Theory, 2014.
- A. Ghasemi, A. S. Motahari, and A. K. Khandani, "Interference alignment for the MIMO interference channel with constant coefficients," IEEE Trans. Inf. Theory, 2014.
- V. R. Cadambe and S. A. Jafar, "Interference alignment and degrees of freedom of the K-user interference channel," IEEE Trans. Inf. Theory, 2008.
