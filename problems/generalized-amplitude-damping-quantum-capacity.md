---
id: generalized-amplitude-damping-quantum-capacity
title: Quantum Capacity and Positivity Threshold of the Generalized Amplitude Damping Channel
summary: The generalized amplitude damping channel models a qubit relaxing toward a bath at nonzero temperature. Its quantum capacity is known at zero temperature, but at any positive temperature neither the capacity nor the damping level at which it vanishes is known.
status: attempted
category: quantum-info
posed_by: Sumeet Khatri, Kunal Sharma, and Mark M. Wilde
posed_year: 2020
tags: [quantum-information, quantum-capacity, qubit-channels, non-unital, degradability]
lean_status: pending
---

## Statement

For $\gamma \in (0, 1)$ and $p \in [0, 1/2]$, the qubit **generalized amplitude damping channel
(GADC)** $\mathcal{A}_{\gamma, p}(\rho) = \sum_{i=0}^{3} K_i \rho K_i^\dagger$ has Kraus operators
$$K_0 = \sqrt{1-p}\begin{pmatrix}1 & 0\\ 0 & \sqrt{1-\gamma}\end{pmatrix},\quad
K_1 = \sqrt{(1-p)\gamma}\begin{pmatrix}0 & 1\\ 0 & 0\end{pmatrix},\quad
K_2 = \sqrt{p}\begin{pmatrix}\sqrt{1-\gamma} & 0\\ 0 & 1\end{pmatrix},\quad
K_3 = \sqrt{p\gamma}\begin{pmatrix}0 & 0\\ 1 & 0\end{pmatrix}.$$
It models relaxation to a thermal bath at finite temperature ($p = 0$ is zero temperature). Its
unassisted quantum capacity is the regularized coherent information
$$Q(\mathcal{A}_{\gamma, p}) = \lim_{n \to \infty} \frac{1}{n} \max_{\rho} I_c\bigl(\rho, \mathcal{A}_{\gamma, p}^{\otimes n}\bigr).$$

**Determine $Q(\mathcal{A}_{\gamma, p})$ for some $p \in (0, 1/2]$, and determine the zero-capacity
boundary**
$$\gamma^*(p) = \inf\{\gamma \in (0,1) : Q(\mathcal{A}_{\gamma, p}) = 0\}.$$
The exact value of $\gamma^*(p)$ at a single $p \in (0, 1/2]$ (for example the symmetric case
$p = 1/2$), or an exact formula for $Q$ at a single non-anti-degradable point with $p > 0$, counts
as an answer.

## Background

Amplitude damping is the standard model of energy relaxation ($T_1$ decay) in superconducting,
trapped-ion and spin qubits, and its finite-temperature version is the GADC. At zero temperature
the channel is degradable or anti-degradable everywhere, so its quantum capacity is a
single-letter formula. At any positive temperature it is neither, and the regularization in the
capacity formula can no longer be removed by standard arguments.

The GADC is non-unital for $p \ne 1/2$, which distinguishes it from the Pauli channels in the
catalog entries `quantum-capacity-depolarizing` and `quantum-capacity-two-pauli`. Its *classical*
capacity is the subject of `holevo-additivity-qubit-channels`.

## What is known

- **Zero temperature (Giovannetti–Fazio 2005):** $\mathcal{A}_{\gamma, 0}$ is degradable for
  $\gamma \le 1/2$ and anti-degradable for $\gamma \ge 1/2$, so $Q(\mathcal{A}_{\gamma, 0})$ has a
  closed single-letter form and $\gamma^*(0) = 1/2$.
- **Classical capacity (Fang 2026, arXiv:2609.14621, unrefereed):** the classical capacity of the
  GADC is settled for all $(\gamma, p)$. This does not settle the quantum capacity.
- **Positive temperature:** for $p \in (0, 1/2]$ the channel is not degradable (source list).
  Khatri, Sharma and Wilde (2020) and Wang, Fang and Duan (2019) give SDP / Rains,
  data-processing and approximate-degradability upper bounds, compared against single-letter and
  few-copy repetition-code coherent-information lower bounds.
- **Threshold lower bounds (2026-12-12, unrefereed, conditional).** [codex-new-r1-h](../attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-codex-new-r1-h.md)
  gives $\gamma^*(p)\ge\frac12-\frac p2+O(p^2)$. [A follow-up](../attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-claude-opus-5-5-thermal-attenuator-transfer.md)
  shows that on Dicke codes $n$ GADC copies tend to a bosonic thermal attenuator with transmissivity
  $T=(1-\gamma)/(1-2\gamma p)$ and photon number $N=p/(1-2p)$ (exact checks to $n=11$; $\gamma=1/2$ maps to the
  attenuator's antidegradable point, parameter algebra in `InfoTheory.PaperProofs.GadcThermalAttenuatorMap`), and,
  pulling back Mele et al. (arXiv:2607.27449v2, Thm. 2), sketches $\gamma^*(p)\ge(2-p)/(2(2-p^2))$ for $0<p<1/2$ and
  $\gamma^*(1/2)>159/359\approx0.4429$ (with Lin, arXiv:2612.04887). Both rest on unrefereed preprints and an unrefereed
  qubit-to-oscillator transfer step.
- **Equivalence with BB84 at $p=1/2$ (2026-12-12).** $\mathcal A_{\gamma,1/2}$ is unitarily equivalent to the BB84
  channel $\mathcal B_q$ with $\gamma=4q(1-q)$ (symbolic check in [this attempt](../attempts/bb84-channel-quantum-capacity/2026-12-12-claude-opus-5-5-gad-and-certificates.md)),
  so the certified (conditional) BB84 bound $q^*>0.1275$ gives $\gamma^*(1/2)>0.444975$.
- **Gap:** for every $p \in (0, 1/2]$ and every non-anti-degradable $\gamma$ a strict gap remains
  between the coherent-information lower bounds and the best SDP, data-processing and
  flag-extension upper bounds, and $\gamma^*(p)$ is unknown (source list).
- **Pitfalls.** Do not confuse the classical capacity of the GADC (settled in the 2026 preprint
  above) with its quantum capacity (open). Since $\mathcal{A}_{\gamma, p}$ is non-unital for
  $p \ne 1/2$, the maximally mixed input is not optimal even for the single-letter coherent
  information.

## References

- V. Giovannetti and R. Fazio, "Information-capacity description of spin-chain correlations,"
  Phys. Rev. A, 2005.
- S. Khatri, K. Sharma, and M. M. Wilde, "Information-theoretic aspects of the generalized
  amplitude-damping channel," Phys. Rev. A, 2020.
- X. Wang, K. Fang, and R. Duan, "Semidefinite programming converse bounds for quantum
  communication," IEEE Trans. Inf. Theory, 2019.
- K. Fang, "Exact classical capacity of generalized amplitude-damping channels and its
  strong-converse exponent," arXiv:2609.14621, 2026 (unrefereed).
