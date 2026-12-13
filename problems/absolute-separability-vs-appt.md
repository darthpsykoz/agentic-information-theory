---
id: absolute-separability-vs-appt
title: Absolute Separability versus Absolute PPT
summary: Some mixed quantum states stay unentangled however they are rotated by a global unitary; others merely stay positive under partial transpose. The first set is contained in the second. Are the two sets equal? This is known for a qubit paired with any system and open already for two qutrits.
status: attempted
category: quantum-info
posed_by: Srinivasan Arunachalam, Nathaniel Johnston, and Vincent Russo
posed_year: 2015
tags: [quantum-information, entanglement, separability, ppt, spectral-conditions, linear-matrix-inequalities]
lean_status: pending
---

## Statement

Let $m \le n$ and let $\rho$ be a density matrix on $\mathbb{C}^m \otimes \mathbb{C}^n$. Call $\rho$

- **absolutely separable** ($\rho \in \mathrm{AS}_{m,n}$) if $U \rho U^\dagger$ is separable for
  every global unitary $U \in \mathrm{U}(mn)$;
- **absolutely PPT** ($\rho \in \mathrm{APPT}_{m,n}$) if $U \rho U^\dagger$ has positive
  semidefinite partial transpose for every $U \in \mathrm{U}(mn)$.

Both properties depend only on the ordered spectrum
$\lambda(\rho) = (\lambda_1 \ge \dots \ge \lambda_{mn})$, and $\mathrm{AS}_{m,n} \subseteq
\mathrm{APPT}_{m,n}$ because separable states are PPT.

**Conjecture (Arunachalam, Johnston and Russo 2015).** $\mathrm{AS}_{m,n} = \mathrm{APPT}_{m,n}$
for all $m, n \ge 2$.

**Problem.** Prove or disprove the conjecture. The first open case is two qutrits ($m = n = 3$):
decide whether every spectrum $\lambda \in \Delta_8$ satisfying Hildebrand's finite family of
linear matrix inequalities for $\mathrm{APPT}_{3,3}$ is absolutely separable, or exhibit such a
$\lambda$ and a unitary $U$ for which $U \operatorname{diag}(\lambda) U^\dagger$ is entangled
(necessarily PPT bound entangled).

## Background

Kuś and Życzkowski (2001) initiated the study of states that remain separable under all global
unitaries, i.e. separability decided by the spectrum alone, and Gurvits and Barnum (2002) found a
separable ball around the maximally mixed state. The PPT analogue is fully computable: the set of
spectra that are PPT under every unitary is cut out by finitely many linear matrix inequalities.
Whether this computable set coincides with the absolutely separable set is the spectral version of
the question of whether the PPT criterion detects all entanglement. The conjecture is
equivalently the statement that no entangled state has an absolutely PPT spectrum.

This entry is distinct from `npt-bound-entanglement`, which concerns distillability of NPT states;
here the question is whether PPT bound entanglement can occur within a unitary orbit whose every
member is PPT.

## What is known

- **APPT is an explicit LMI set:** Verstraete, Audenaert and De Moor (2001) and Hildebrand (2007)
  characterized $\mathrm{APPT}_{m,n}$ by a finite family of linear matrix inequalities in the
  eigenvalues $\lambda$.
- **Qubit–qudit case solved:** $\mathrm{AS}_{2,n} = \mathrm{APPT}_{2,n}$ for every $n \ge 2$
  (Hildebrand 2007; Johnston 2013).
- **Conjecture:** Arunachalam, Johnston and Russo (2015) conjectured
  $\mathrm{AS} = \mathrm{APPT}$ in all dimensions.
- **Purity maxima (2026, unrefereed preprints):** Tran (arXiv:2611.01306, arXiv:2611.01492)
  determined the maximum purity of $\mathrm{APPT}$ states in $3 \otimes n$ and in large-$n$
  $m \otimes n$ systems, and showed that the unique purity-maximizing $\mathrm{APPT}$ spectra are
  also absolutely separable; full set equality remains open.
- **Pitfalls (source):** a single PPT bound-entangled state does not refute the conjecture; its
  spectrum must satisfy all $\mathrm{APPT}$ LMIs, so that no global unitary makes it NPT.
  Conversely, purity or Frobenius-ball arguments cannot settle boundary spectra outside the
  Gurvits–Barnum ball.

## References

- R. Hildebrand, "Positive partial transpose from spectra," Phys. Rev. A, 2007.
- N. Johnston, "Separability from spectrum for qubit–qudit states," Phys. Rev. A, 2013.
- S. Arunachalam, N. Johnston, and V. Russo, "Is absolute separability determined by the partial
  transpose?," Quantum Inf. Comput., 2015.
- A. T. Tran, "Maximum purity of absolutely separable and absolutely PPT states in qutrit–qudit
  systems," arXiv:2611.01306, 2026 (unrefereed).
- A. T. Tran, "Purity maxima, absolute separability, and spectral volumes of absolutely PPT
  states," arXiv:2611.01492, 2026 (unrefereed).
