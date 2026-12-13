---
id: ame-states-existence
title: Existence of Absolutely Maximally Entangled States AME(n, d)
summary: An absolutely maximally entangled state of n quantum systems of dimension d looks completely random on every half of the parties. Such states are quantum MDS codes. For which n and d do they exist? Qubits are settled, but small cases such as eight parties of dimension four remain open.
status: attempted
category: quantum-info
posed_by: Andrew J. Scott (bounds); Felix Huber and Nikolai Wyderka (table of open cases)
posed_year: 2004
tags: [quantum-information, multipartite-entanglement, quantum-mds-codes, perfect-tensors, orthogonal-arrays]
lean_status: pending
---

## Statement

Let $n, d \ge 2$ be integers. A pure state $|\psi\rangle \in (\mathbb{C}^d)^{\otimes n}$ is
**absolutely maximally entangled**, written $\mathrm{AME}(n, d)$, if for every subset
$S \subseteq \{1, \dots, n\}$ with $|S| \le \lfloor n/2 \rfloor$ the reduced density matrix
is maximally mixed:
$$
\rho_S = \operatorname{Tr}_{S^c} |\psi\rangle\langle\psi| = \frac{I}{d^{|S|}} .
$$
Equivalently, $|\psi\rangle$ is a pure quantum MDS code $((n, 1, \lfloor n/2 \rfloor + 1))_d$
(a "perfect tensor").

Let $\mathcal{A} = \{(n, d) \in \mathbb{Z}_{\ge 2}^2 : \text{an } \mathrm{AME}(n, d) \text{ state exists}\}$.

**Problem.** Determine the set $\mathcal{A}$. As the first concrete target, decide whether an
$\mathrm{AME}(8, 4)$ state exists. An answer is either an explicit state (or construction)
satisfying the definition, or a proof that none exists.

## Background

AME states are the quantum analogue of MDS codes and of orthogonal arrays of maximal strength:
every bipartition into a smaller and a larger part is maximally entangled. They are used in
quantum secret sharing, holographic codes and multipartite teleportation, and the question of
their existence is listed as an open problem in the IQOQI Vienna list of open quantum problems
(problem 35). Huber and Wyderka maintain a table of the pairs $(n, d)$ for which existence is
known, ruled out, or open.

The problem is a quantum counterpart of the classical MDS conjecture (see the catalog entry
`mds-conjecture`): classical MDS codes and orthogonal arrays give AME states, but quantum
superposition allows AME states that have no classical counterpart.

**Related question (from the source).** Determine the asymptotic behaviour of
$n_{\max}(d) = \max\{n : (n, d) \in \mathcal{A}\}$ as $d \to \infty$, relative to Scott's
$O(d^2)$ upper bound and the Reed–Solomon-type constructions at $n = d + 1$ or $n = 2d$.

## What is known

- **Qubits ($d = 2$), settled:** $\mathrm{AME}(n, 2)$ exists if and only if
  $n \in \{2, 3, 5, 6\}$ (Scott 2004; Huber, Gühne and Siewert 2017, who ruled out
  $\mathrm{AME}(7, 2)$ via Bloch-representation constraints).
- **Four parties ($n = 4$):** existence is equivalent to two-unitary matrices (quantum
  orthogonal Latin squares). Euler's 36-officers problem has no classical solution at $d = 6$,
  yet Rather, Burchardt, Bruzda, Rajchel-Mieldzioć, Lakshminarayan and Życzkowski (2022)
  constructed an $\mathrm{AME}(4, 6)$ state, completing $n = 4$ for all $d \ne 2$.
- **Qutrits ($d = 3$):** $\mathrm{AME}(n, 3)$ is known to exist for
  $n \in \{2, 3, 4, 5, 6, 7, 9, 10\}$ and not to exist for $n = 8$ (source; Huber–Wyderka table).
- **General upper bounds:** Scott (2004) proved $n \le 2(d^2 - 1)$ for even $n$ and
  $n \le 2d(d + 1) - 1$ for odd $n$. Huber, Eltschka, Siewert and Gühne (2018) proved sharper
  linear-programming shadow-inequality bounds that rule out many further pairs.
- **Open small cases:** besides $\mathrm{AME}(8, 4)$, the case $\mathrm{AME}(8, 6)$ is open ($\mathrm{AME}(12,5)$ was constructed by Bevins and Bidav, arXiv:2608.05781, and $\mathrm{AME}(11,5)$ follows by projecting one party; noted 2026-12-12); neither constructions from orthogonal
  arrays, graph states or algebraic-geometry quantum MDS codes, nor shadow-inequality,
  Lovász-theta or SDP nonexistence certificates currently settle them (source).
- **Restrictions on AME(8,4) (2026-12-12, unrefereed).** An AME(8,4) cannot be a Clifford image of any product of pure blocks of up to three qubits, and needs at least six arbitrary-angle Pauli rotations in a Clifford-plus-rotations preparation ([codex-new-r1-d](../attempts/ame-states-existence/2026-12-12-codex-new-r1-d.md)). For even $N$, a $\mathbb Z_{p^k}$ stabilizer AME state exists iff a prime-dimension-$p$ stabilizer AME state does (mod-$p$ reduction and Hensel lifting); hence there is no $\mathbb Z_4$ or mixed $\mathbb Z_4$/qubit-pair stabilizer AME(8,4), and with Ball–Moreno–Simoens's qubit-pair result no stabilizer AME(8,4) for any product of abelian Pauli-type groups. For even $d$ and even $N$, $\mathbb Z_d$ stabilizer AME states exist only for $N=2,6$ (containing Wójcik et al., arXiv:2603.18193). Non-stabilizer AME(8,4) remains open. [Attempt](../attempts/ame-states-existence/2026-12-12-claude-opus-5-5-cyclic-stabilizer.md).
- **Pitfall:** classical orthogonal arrays (minimum-support AME states) do not capture all AME
  states. $\mathrm{AME}(4, 6)$ has no classical orthogonal-array counterpart (Rather et al. 2022),
  because superposition allows non-monomial two-unitary matrices. Classical MDS or OA existence
  and quantum $\mathrm{AME}(n, d)$ existence must be kept apart.

## References

- A. J. Scott, "Multipartite entanglement, quantum-error-correcting codes, and entangling power
  of quantum evolutions," Phys. Rev. A, 2004.
- F. Huber, O. Gühne, and J. Siewert, "Absolutely maximally entangled states of seven qubits do
  not exist," Phys. Rev. Lett., 2017.
- F. Huber, C. Eltschka, J. Siewert, and O. Gühne, "Bounds on absolutely maximally entangled
  states from shadow inequalities, and the quantum MacWilliams identity," J. Phys. A, 2018.
- S. A. Rather, A. Burchardt, W. Bruzda, G. Rajchel-Mieldzioć, A. Lakshminarayan, and
  K. Życzkowski, "Thirty-six entangled officers of Euler: Quantum solution to a classically
  impossible problem," Phys. Rev. Lett., 2022.
