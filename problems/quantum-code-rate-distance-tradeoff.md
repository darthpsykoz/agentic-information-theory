---
id: quantum-code-rate-distance-tradeoff
title: Asymptotic Rate–Distance Tradeoff of Quantum Error-Correcting Codes
summary: What is the best rate of a qubit quantum error-correcting code whose distance is a fixed fraction of its length? Random stabilizer codes reach positive rate up to relative distance about 0.189, while linear-programming bounds only rule out distances beyond one third. The true tradeoff is unknown.
status: attempted
category: coding-theory
posed_by: Peter Shor and Raymond Laflamme; Eric Rains; Alexei Ashikhmin and Simon Litsyn
posed_year: 1999
tags: [coding-theory, quantum-codes, gilbert-varshamov, linear-programming-bound, stabilizer-codes]
lean_status: pending
---

## Statement

A **quantum code** of length $n$ is a subspace $\mathcal{Q} \subseteq (\mathbb{C}^2)^{\otimes n}$
with orthogonal projector $P$. It has **minimum distance** $d$ if for every $n$-qubit Pauli
operator $E$ of weight less than $d$ there is a scalar $c(E)$ with $P E P = c(E) P$
(Knill–Laflamme condition). Let $K_Q(n, d)$ be the maximum dimension of an $n$-qubit quantum code
of minimum distance at least $d$, and for relative distance $\delta \in (0, 1/2)$ let
$$R_Q(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_2 K_Q\bigl(n, \lfloor \delta n \rfloor\bigr),$$
with $R_Q^{\mathrm{stab}}(\delta)$ defined in the same way over stabilizer (additive) codes. Let
$H_2$ be the binary entropy function and
$$R_{\mathrm{QGV}}(\delta) = 1 - H_2(\delta) - \delta \log_2 3$$
the quantum Gilbert–Varshamov (QGV) rate, positive for $\delta < \delta_{\mathrm{QGV}} \approx 0.18929$.

**Determine $R_Q(\delta)$.** The crisp target is the **zero-rate threshold**
$$\delta_Q^* = \sup\{\delta : R_Q(\delta) > 0\}, \qquad \delta_{\mathrm{QGV}} \le \delta_Q^* \le 1/3,$$
for example by proving $\delta_Q^* < 1/3$ or $\delta_Q^* > \delta_{\mathrm{QGV}}$. Deciding whether
the QGV bound is asymptotically tight, $R_Q(\delta) = R_{\mathrm{QGV}}(\delta)$ on
$(0, \delta_{\mathrm{QGV}})$, also counts as an answer.

## Background

This is the quantum analogue of the classical question of whether the binary Gilbert–Varshamov
bound is tight (catalog entry `gilbert-varshamov-binary`). It differs in two ways. Quantum codes
can be *degenerate*: distinct low-weight errors may act identically on the code, so
sphere-packing (quantum Hamming) arguments do not apply to all codes. And the known converses come
from quantum weight enumerators and shadow enumerators, which give a linear program much as
Delsarte's does classically.

The catalog entry `quantum-ldpc-rate-distance` asks whether constant-weight quantum LDPC codes can
reach the CSS Gilbert–Varshamov rate. This entry asks for the optimal tradeoff over *all*
quantum codes, with no sparsity constraint.

**Related questions.** (a) Can degenerate or non-additive qubit codes asymptotically beat the
QGV bound? (b) Is $R_Q = R_Q^{\mathrm{stab}}$? (c) Close the gap on all of
$(0, \delta_{\mathrm{QGV}})$ between $R_{\mathrm{QGV}}$ and the Ashikhmin–Litsyn quantum LP bound.

## What is known

- **QGV lower bound (Calderbank–Shor 1996; Steane 1996; Ekert–Macchiavello 1996; Feng–Ma 2004):**
  $R_Q(\delta) \ge R_Q^{\mathrm{stab}}(\delta) \ge 1 - H_2(\delta) - \delta\log_2 3$, positive up to
  $\delta \approx 0.18929$ and achieved by random stabilizer codes. CSS codes achieve
  $1 - 2H_2(\delta)$, positive up to $\delta \approx 0.1100$.
- **Larger alphabets (Ashikhmin–Litsyn–Tsfasman 2001):** algebraic-geometry codes beat the QGV
  bound for alphabet size $q \ge 7$, but not for qubits (source list).
- **Quantum weight enumerators (Shor–Laflamme 1997):** quantum MacWilliams identities, the basis of
  the LP converses.
- **Shadow bound (Rains 1999):** via shadow enumerators, every $n$-qubit code corrects at most
  $\lfloor (n+1)/6 \rfloor$ errors, so $d \le n/3 + O(1)$ and $\delta_Q^* \le 1/3$.
- **Quantum LP bound (Rains 1999; Ashikhmin–Litsyn 1999):** for stabilizer codes it matches binary
  self-dual LP bounds and drops to $0$ around $\delta \approx 0.315$ to $1/3$ (source list); see
  also Ashikhmin–Barg–Knill–Litsyn (2000).
- **Gap:** $0.18929 \lesssim \delta_Q^* \le 1/3$, with a gap across the whole rate curve; even
  tightening $\delta_Q^*$ strictly below $1/3$ for general non-additive codes is open.
- **Pitfall.** Because of degeneracy, the naive quantum Hamming bound applies only to
  non-degenerate codes. A converse for all quantum codes must use the Shor–Laflamme / Rains
  shadow LP constraints rather than sphere packing.

## References

- P. W. Shor and R. Laflamme, "Quantum analog of the MacWilliams identities for classical coding
  theory," Phys. Rev. Lett., 1997.
- E. M. Rains, "Quantum shadow enumerators," IEEE Trans. Inf. Theory, 1999.
- A. Ashikhmin and S. Litsyn, "Upper bounds on the size of quantum codes," IEEE Trans. Inf.
  Theory, 1999.
- A. Ashikhmin, A. Barg, E. Knill, and S. Litsyn, "Quantum error detection II: Bounds,"
  IEEE Trans. Inf. Theory, 2000.
