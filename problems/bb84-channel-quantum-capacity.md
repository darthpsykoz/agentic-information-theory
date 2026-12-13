---
id: bb84-channel-quantum-capacity
title: Quantum Capacity and Positivity Threshold of the Independent Bit-Flip and Phase-Flip (BB84) Channel
summary: The BB84 channel flips a qubit's bit and its phase independently, each with probability q. Up to what noise level can it carry quantum information? Degenerate codes work past q ≈ 0.110 (conditionally to 0.1275) and upper bounds rule out q above about 0.146; the exact threshold and capacity are unknown.
status: attempted
category: quantum-info
posed_by: Peter Shor and John Preskill (hashing bound); Graeme Smith and John Smolin
posed_year: 2000
tags: [quantum-information, quantum-capacity, pauli-channel, degenerate-codes, qkd]
lean_status: pending
---

## Statement

For $q \in (0, 1/2)$ the **independent $X$–$Z$ (BB84) channel** on a qubit applies a bit flip $X$
and, independently, a phase flip $Z$, each with probability $q$:
$$\mathcal{B}_q(\rho) = (1-q)^2 \rho + q(1-q)\,(X\rho X + Z\rho Z) + q^2\, Y\rho Y .$$
Its **unassisted (one-way) quantum capacity** is the regularized coherent information
$$Q(\mathcal{B}_q) = \lim_{n \to \infty} \frac{1}{n} \max_{\rho} I_c\bigl(\rho, \mathcal{B}_q^{\otimes n}\bigr),$$
and its **positivity threshold** is $q^*_{\mathrm{1\text{-}way}} = \sup\{q : Q(\mathcal{B}_q) > 0\}$.

**Determine $q^*_{\mathrm{1\text{-}way}}$.** An exact value counts as an answer; so does an exact
formula for $Q(\mathcal{B}_q)$ at any single $q \in (0, q^*_{\mathrm{1\text{-}way}})$.

## Background

$\mathcal{B}_q$ is the channel induced by the BB84 quantum key distribution protocol when bit and
phase errors are independent, and it is the natural noise model for CSS codes, which correct $X$
and $Z$ errors separately. The hashing bound $1 - 2h_2(q)$ (the CSS-code rate) is achievable, but
degenerate codes can do better, so the quantum capacity is not given by the single-letter
coherent information, and its threshold is unknown.

It is a four-Kraus product-Pauli channel, distinct from the depolarizing channel and from the
two-Pauli channel ($p_Y = 0$) in the catalog entries `quantum-capacity-depolarizing` and
`quantum-capacity-two-pauli`.

**Related questions.** (a) The exact capacity in the low-noise regime $q \to 0$. (b) The
one-way *private* capacity of $\mathcal{B}_q$ and its threshold.

## What is known

- **Hashing lower bound (Shor–Preskill 2000):** $Q(\mathcal{B}_q) \ge Q^{(1)}(\mathcal{B}_q) =
  \max\{0,\ 1 - 2h_2(q)\}$, which vanishes at $q_{\mathrm{hash}} \approx 0.110028$.
- **Degenerate codes (Smith–Smolin 2007; Fern–Whaley 2008):** concatenated degenerate codes push
  positivity of the quantum capacity slightly past hashing, to $q \approx 0.112$ (source list).
- **Upper bounds (Smith–Smolin 2008; Sutter et al. 2017; Wang–Fang–Duan 2019):** additive
  extensions, no-cloning, approximate degradability and SDP bounds give
  $q^*_{\mathrm{1\text{-}way}} \le 0.1464$, and about $0.14$ via flag-channel extensions (source
  list). So, from the published literature, $0.112 \lesssim q^*_{\mathrm{1\text{-}way}} \lesssim 0.146$, and
  $Q(\mathcal{B}_q)$ is unknown for every $q \in (0, q^*_{\mathrm{1\text{-}way}})$.
- **Oscillator-code lower bounds (2026-12-12, unrefereed, conditional).** Via an unrefereed but audited
  qubit-to-oscillator transfer theorem (`attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, Claim 1),
  [codex-new-r1-c](../attempts/bb84-channel-quantum-capacity/2026-12-12-codex-new-r1-c.md) gives $q^*>0.12680$ (from
  Lin's reported witness), and [a follow-up](../attempts/bb84-channel-quantum-capacity/2026-12-12-claude-opus-5-5-gad-and-certificates.md)
  certifies an explicit rank-2 mod-3 bosonic code with two independent interval checkers (Arb and mpmath), giving
  $q^*>51/400=0.1275$. It also shows that $\mathcal B_q$ is, up to a fixed rotation, the generalized amplitude damping
  channel $\mathcal A_{4q(1-q),1/2}$, so $\gamma^*(1/2)=4q^*(1-q^*)$ (see `generalized-amplitude-damping-quantum-capacity`).
- **One-way private key (Smith–Renes–Smolin 2008):** the higher figure $0.1292$ is a threshold for
  the one-way *private key* rate, not the quantum capacity.
- **Two-way QKD threshold (Mishra–Senthilkumar 2026, arXiv:2612.06566; Shin Sun–Bhatti–Elkouss,
  Dec 2026; both unrefereed):** the QBER threshold of BB84 with two-way classical post-processing
  is claimed to be exactly $1/5 = 0.20$. This is a different quantity.
- **Pitfall.** Keep four quantities apart: (1) the unassisted one-way quantum capacity (this
  problem; about $0.112$ to $0.146$); (2) the one-way private capacity ($0.1292$ by
  Smith–Renes–Smolin 2008); (3) the two-Pauli channel with $p_Y = 0$; (4) the two-way QKD error
  threshold ($0.20$, 2026 preprints).

## References

- P. W. Shor and J. Preskill, "Simple proof of security of the BB84 quantum key distribution
  protocol," Phys. Rev. Lett., 2000.
- G. Smith and J. A. Smolin, "Degenerate quantum codes for Pauli channels," Phys. Rev. Lett., 2007.
- J. Fern and K. B. Whaley, "Lower bounds on the nonzero capacity for Pauli channels,"
  Phys. Rev. A, 2008.
- X. Wang, K. Fang, and R. Duan, "Semidefinite programming converse bounds for quantum
  communication," IEEE Trans. Inf. Theory, 2019.
- A. Mishra and S. Senthilkumar, "Resolution of the BB84 bound-secrecy problem and exact limits of
  classical key distillation," arXiv:2612.06566, 2026 (unrefereed).
