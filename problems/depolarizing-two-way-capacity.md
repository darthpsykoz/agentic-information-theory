---
id: depolarizing-two-way-capacity
title: Two-Way Assisted Quantum Capacity of the Qubit Depolarizing Channel
summary: If sender and receiver may talk freely over a classical side channel, how many qubits per use can a depolarizing qubit channel carry? This equals the distillable entanglement of a two-qubit Werner state. It is positive exactly below noise 1/2, but its value is unknown everywhere in between.
status: attempted
category: quantum-info
posed_by: Charles H. Bennett, David P. DiVincenzo, John A. Smolin, and William K. Wootters
posed_year: 1996
tags: [quantum-information, two-way-capacity, entanglement-distillation, depolarizing-channel, werner-states]
lean_status: pending
---

## Statement

For $p \in (0, 3/4)$ the qubit **depolarizing channel** is
$$\mathcal{D}_p(\rho) = (1-p)\rho + \frac{p}{3}\,(X\rho X + Y\rho Y + Z\rho Z).$$
Its **two-way assisted quantum capacity** $Q_2(\mathcal{D}_p)$ is the maximal rate (qubits, or
ebits, per channel use) achievable by adaptive protocols in which channel uses may be interleaved
with unlimited local operations and two-way classical communication (LOCC). Because
$\mathcal{D}_p$ is teleportation-covariant,
$$Q_2(\mathcal{D}_p) = E_D\bigl(J(\mathcal{D}_p)\bigr),$$
the two-way distillable entanglement of its Choi state $J(\mathcal{D}_p)$, a two-qubit isotropic
(equivalently, up to a local unitary, Werner) state with singlet fidelity $F = 1 - p$.

**Determine $Q_2(\mathcal{D}_p)$ for some $p \in (0, 1/2)$.** An exact value at a single such $p$
(for example the benchmarks $p = 0.1$ or $p = 0.25$) counts as an answer; equivalently, determine
the distillable entanglement of a two-qubit Werner state with fidelity $F \in (1/2, 1)$.

## Background

Entanglement distillation was introduced by Bennett, DiVincenzo, Smolin and Wootters (1996)
together with the recurrence and hashing protocols, and the two-qubit Werner state was its first
test case. Thirty years later its distillable entanglement is still unknown, and so is the
two-way capacity of the most basic qubit noise model. The unassisted quantum capacity of the
same channel is the catalog entry `quantum-capacity-depolarizing`; existence of NPT bound
entanglement in higher dimensions is `npt-bound-entanglement`.

Unlike the unassisted problem, the positivity threshold here is settled: the difficulty is
entirely in the value.

**Related questions.** The two-way capacity and the exact two-way distillability threshold
of the qudit depolarizing channel for $d \ge 3$, where NPT bound entanglement makes even the
threshold delicate.

## What is known

- **Zero region:** $\mathcal{D}_p$ is entanglement-breaking (its Choi state is PPT, hence
  separable) iff $p \ge 1/2$, so $Q_2(\mathcal{D}_p) = 0$ for $p \ge 1/2$ (source list).
- **Positivity threshold settled at $p_2^* = 1/2$ (Horodecki–Horodecki–Horodecki 1997):** every
  two-qubit NPT state is distillable, so $Q_2(\mathcal{D}_p) > 0$ for all $p < 1/2$.
- **Lower bounds:** hashing gives $Q_2(\mathcal{D}_p) \ge 1 - h_2(p) - p\log_2 3$, improved by
  two-way recurrence protocols (Bennett et al. 1996; Deutsch et al. 1996) and modern adaptive
  protocols.
- **Upper bounds:** the Rains bound (Rains 2001); the relative entropy of entanglement of the
  isotropic Choi state, $1 - h_2(1-p)$ for $p < 1/2$ (Pirandola–Laurenza–Ottaviani–Banchi 2017);
  SDP max-Rains and squashed-entanglement bounds (Wang–Fang–Duan 2019).
- **Gap:** for every $p \in (0, 1/2)$ a wide gap remains between achievable distillation rates and
  the best upper bounds (source list).
- **Pitfall.** Do not claim that the positivity threshold of $Q_2(\mathcal{D}_p)$ is open: for
  qubits all NPT Choi states are distillable, so $Q_2(\mathcal{D}_p) > 0 \iff p < 1/2$. For qudit
  depolarizing channels with $d \ge 3$ the two-way distillability threshold is delicate because of
  possible NPT bound entanglement.

## References

- C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, and W. K. Wootters, "Mixed-state entanglement and
  quantum error correction," Phys. Rev. A, 1996.
- E. M. Rains, "A semidefinite program for distillable entanglement," IEEE Trans. Inf. Theory,
  2001.
- S. Pirandola, R. Laurenza, C. Ottaviani, and L. Banchi, "Fundamental limits of repeaterless
  quantum communications," Nat. Commun., 2017.
- X. Wang, K. Fang, and R. Duan, "Semidefinite programming converse bounds for quantum
  communication," IEEE Trans. Inf. Theory, 2019.
