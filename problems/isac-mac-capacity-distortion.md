---
id: isac-mac-capacity-distortion
title: Capacity–Distortion Region of the Two-User Integrated Sensing and Communication MAC
summary: In integrated sensing and communication, a transmitter's signal both carries data and probes the environment through its radar echo. For one transmitter the optimal tradeoff is known. For two transmitters that share a channel and sense a common state, inner and outer bounds still do not match.
status: attempted
category: network-info-theory
posed_by: Kobayashi, Hamad, Kramer and Caire
posed_year: 2019
tags: [integrated-sensing-communication, multiple-access-channel, state-estimation, generalized-feedback, capacity-distortion]
lean_status: pending
---

## Statement

A **two-user ISAC multiple-access channel** is a memoryless state-dependent channel
$$W(y, z_1, z_2 \mid x_1, x_2, s), \qquad S_i \stackrel{\text{i.i.d.}}{\sim} P_S,$$
with finite alphabets. Transmitter $k\in\{1,2\}$ has a message $M_k$ uniform on $[1:2^{nR_k}]$. At time
$i$ it sends $X_{k,i} = f_{k,i}(M_k, Z_k^{i-1})$, using the strictly causal echo (generalized feedback)
$Z_k^{i-1}$. The receiver observes $Y^n$ together with the state $S^n$ and decodes $(\hat M_1, \hat M_2)$.
After the block, transmitter $k$ estimates the state as $\hat S_k^n = h_k(M_k, X_k^n, Z_k^n)$. A tuple
$(R_1, R_2, D_1, D_2)$ is **achievable** if there are codes with
$\Pr[(\hat M_1,\hat M_2)\neq(M_1,M_2)]\to 0$ and
$$\limsup_{n\to\infty}\ \frac{1}{n}\sum_{i=1}^n \mathbb{E}\big[d_k(S_i, \hat S_{k,i})\big] \le D_k, \qquad k=1,2,$$
for given distortion measures $d_1, d_2$. The capacity–distortion region $\mathcal{C}_{\mathrm{ISAC}}$ is the
closure of the set of achievable tuples.

**Problem.** Determine $\mathcal{C}_{\mathrm{ISAC}}$ by a single-letter (computable) expression for
general two-user ISAC MACs. A concrete target is the two-user Gaussian ISAC MAC, in which both
transmitters sense a common state $S$ through their echoes. Inner and outer bounds are known there but
do not match. An answer is a characterization that matches on a nontrivial class including that
Gaussian case, or a proof that no single-letter formula of the standard type is tight.

## Background

Integrated sensing and communication (ISAC) lets one waveform carry data and act as a radar probe. In
the monostatic model the transmitter observes its own echo $Z_i$ and estimates the channel state from
it, while the receiver decodes the message. For one transmitter with i.i.d. state the problem is solved
(Kobayashi, Caire and Kramer 2018). Sensing then acts as an input cost, and the echo does not raise the
communication rate.

With several users the echo also tells each transmitter something about the other's signal. It can then
support cooperative coding as in the MAC with generalized feedback, so the echo enlarges multi-user
regions (Kobayashi, Hamad, Kramer and Caire 2019). This coupling between sensing and cooperation is what
breaks the single-letter arguments that work for one user. The two-user MAC is the simplest multi-user
ISAC model with this feature. It inherits the difficulty of the MAC with generalized feedback, whose
capacity region is itself open; see the catalog entry `mac-with-feedback`.

**Related questions.** (a) The capacity–distortion region of the *non-degraded* two-user ISAC broadcast
channel, including the Gaussian MIMO ISAC broadcast channel. The physically degraded case is solved
(Ahmadipour, Kobayashi, Wigger and Caire 2024). (b) Point-to-point ISAC with a **Markov** state
sequence $S^n$ (target tracking): even a single-letter or dynamic-programming characterization of the
capacity–distortion tradeoff is open, and adaptive closed-loop probing strictly beats memoryless input
distributions (source entry).

## What is known

- **Point-to-point, i.i.d. state.** For the memoryless monostatic channel with i.i.d. state, generalized
  echo feedback $Z_i=\phi(X_i,S_i,W_i)$ and state known at the receiver, the capacity–distortion function
  is $C(D)=\max_{P_X:\ \mathbb{E}[c(X)]\le D} I(X;Y\mid S)$, where $c(x)$ is the expected distortion of the
  best estimator of $S$ given $X=x$ and the echo (Kobayashi, Caire and Kramer 2018; Ahmadipour,
  Kobayashi, Wigger and Caire 2024). Feedback does not help communication there, and optimal sensing
  reduces to an input-cost constraint.
- **Physically degraded broadcast channel.** The exact capacity–distortion region of two-user
  physically degraded ISAC broadcast channels is known (Ahmadipour, Kobayashi, Wigger and Caire 2024).
- **MAC and general broadcast channel.** Only inner and outer bounds are known; they show that echo
  feedback enlarges multi-user regions via cooperative coding (Kobayashi, Hamad, Kramer and Caire 2019;
  Ahmadipour, Wigger and Kobayashi). For the two-user Gaussian ISAC MAC and the non-degraded Gaussian
  MIMO ISAC broadcast channel, the bounds do not match (source entry).
- **Gaussian MIMO point-to-point.** Xiong, Liu, Cui, Yuan, Han and Caire (2023) characterized the
  tradeoff between deterministic and random signaling for Gaussian MIMO point-to-point ISAC.
- **Pitfall.** Point-to-point memoryless ISAC with i.i.d. state and receiver CSI, and the physically
  degraded two-user ISAC broadcast channel, are solved (Kobayashi, Caire and Kramer 2018; Ahmadipour et
  al. 2024). The open cases are general multi-user ISAC (MAC, non-degraded BC, interference channel with
  feedback) and ISAC with Markov state.
- **General MAC bounds (Liu, Li, Liu, Ong and Yener, IEEE T-IT 2025).** Inner and outer bounds for the multiple-access ISAC model (Thm. 3 outer bound), including a state-forwarding gain example.
- **Partial cribbing class (2026-12-12, codex-new-r1-f, unrefereed).** A class with deterministic partial cribbing and independent state components is characterized by charging interactive sensing against the two cribbing entropies; on one binary MAC the zero-distortion sum capacity is $1-(\log_2e)/4$, where Liu et al.'s inner and outer bounds give 0 and 1. [Attempt](../attempts/isac-mac-capacity-distortion/2026-12-12-codex-new-r1-f.md).
- **Non-cooperative echoes settled (2026-12-12, unrefereed).** When each echo depends only on its own input, the common state and echo noise independent of the receiver noise (receiver knows the state), the region is the time-shared MAC pentagon with each user's sensing as a per-input cost; the converse is new and the Kobayashi–Hamad–Kramer–Caire (2019) scheme achieves it. Both published outer bounds (KHKC 2019 Thm. 1; Liu et al. 2025 Thm. 3) are strictly loose in this class, and the noise-independence hypothesis cannot be dropped (binary counterexample). The Gaussian orthogonal-echo MAC $Z_k=h_kSX_k+N_k$ is settled up to input optimization (sketch); the cross-echo model $Z_k=S(X_1+X_2)+N_k$ remains open, and the Gaussian target above should be read as that model. [Attempt](../attempts/isac-mac-capacity-distortion/2026-12-12-claude-opus-5-5-noncooperative-echo.md).

## References

- M. Kobayashi, G. Caire, and G. Kramer, "Joint state sensing and communication: Optimal tradeoff for a
  memoryless case," IEEE ISIT, 2018.
- M. Kobayashi, H. Hamad, G. Kramer, and G. Caire, "Joint state sensing and communication over
  memoryless multiple access channels," IEEE ISIT, 2019.
- Y. Xiong, F. Liu, Y. Cui, W. Yuan, T. X. Han, and G. Caire, "On the fundamental tradeoff of integrated
  sensing and communications under Gaussian channels," IEEE Trans. Inf. Theory, 2023.
- M. Ahmadipour, M. Kobayashi, M. Wigger, and G. Caire, "An information-theoretic approach to joint
  sensing and communication," IEEE Trans. Inf. Theory, 2024.
