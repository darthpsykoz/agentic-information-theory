---
id: mutually-unbiased-bases-composite
title: Maximal Sets of Mutually Unbiased Bases in Dimension 10 and Other Composite Dimensions
summary: Mutually unbiased bases are measurement bases that reveal nothing about each other, used for quantum state estimation and key distribution. In prime-power dimensions d there are d + 1 of them. Dimension 6 has just been settled at 3; dimension 10 is now the smallest open case.
status: attempted
category: quantum-info
posed_by: Gerhard Zauner
posed_year: 1999
tags: [quantum-information, mutually-unbiased-bases, quantum-measurements, complex-hadamard-matrices, combinatorics]
lean_status: pending
---

## Statement

Two orthonormal bases $\{|e_i\rangle\}_{i=1}^d$ and $\{|f_j\rangle\}_{j=1}^d$ of $\mathbb{C}^d$ are **mutually unbiased** if
$$|\langle e_i \mid f_j \rangle|^2 = \frac{1}{d} \quad \text{for all } i, j.$$
Let $N(d)$ be the maximum number of orthonormal bases of $\mathbb{C}^d$ that are pairwise mutually unbiased. It is elementary that $3 \le N(d) \le d + 1$ for every $d \ge 2$.

**Problem.** Determine $N(10)$. In particular, prove that $N(10) = 3$ (no four pairwise mutually unbiased bases exist in $\mathbb{C}^{10}$), or exhibit four such bases.

An answer is the exact value of $N(10)$, with a proof of the upper bound and an explicit construction for the lower bound.

## Background

Mutually unbiased bases (MUBs) are maximally incompatible quantum measurements: if a state is an eigenstate of one basis, every outcome of the other basis is equally likely. A complete set of $d + 1$ MUBs gives optimal state tomography (Wootters–Fields 1989) and underlies quantum key distribution protocols such as BB84 and the six-state protocol. Equivalently, a set of MUBs containing the standard basis is a set of complex Hadamard matrices, scaled by $1/\sqrt{d}$, whose pairwise products $H_a^* H_b/\sqrt{d}$ are again complex Hadamard.

In every prime-power dimension $d = p^r$, finite-field constructions give a complete set of $d + 1$ MUBs. Whether complete sets exist in any other dimension is a long-standing open question. The smallest composite case, $d = 6$, was conjectured by Zauner (1999) to have $N(6) = 3$, and this has now been settled (see below). Dimension $10$ is the new smallest open case.

**Related questions.** (i) Determine $N(12)$, $N(14)$ and $N(15)$. (ii) Prove or disprove the prime-power conjecture: $N(d) = d + 1$ if and only if $d$ is a prime power. Equivalently, show that $N(d) < d + 1$ for some (or every) non-prime-power $d$.

## What is known

- **Prime powers.** For $d = p^r$, finite-field / Weyl–Heisenberg constructions give $N(d) = d + 1$ (Wootters–Fields 1989).
- **Composite dimensions, lower bounds.** For $d = \prod_i p_i^{r_i}$, tensor products of complete sets give $N(d) \ge \min_i p_i^{r_i} + 1$ (see the survey of Durt, Englert, Bengtsson and Życzkowski 2010). Wocjan and Beth (2005) used mutually orthogonal Latin squares to improve this to $N(d) \ge \Omega(d^{1/14.8})$ for square dimensions $d$.
- **Dimension 6 settled.** $N(6) = 3$, as conjectured by Zauner (1999): Wuttig and Tindall (arXiv:2611.06917, 2026, preprint pending peer review) rule out four MUBs in $\mathbb{C}^6$ using the topology of complex Hadamard matrices and rigorous interval arithmetic.
- **Dimension 10 and 12.** Only $3 \le N(10) \le 11$ and $4 \le N(12) \le 13$ are known unconditionally (curated source, 2026).
- **Pitfalls.** Dimension $6$ is now closed and should not be listed as open. The non-existence of a projective plane of order $10$ (Lam–Thiel–Swiercz 1989) does *not* by itself rule out $11$ MUBs in $\mathbb{C}^{10}$.

## References

- W. K. Wootters and B. D. Fields, "Optimal state-determination by mutually unbiased measurements," *Ann. Phys.*, 1989.
- P. Wocjan and T. Beth, "New construction of mutually unbiased bases in square dimensions," *Quantum Inf. Comput.*, 2005.
- T. Durt, B.-G. Englert, I. Bengtsson, and K. Życzkowski, "On mutually unbiased bases," *Int. J. Quantum Inf.*, 2010.
- Wuttig and Tindall, "Using topology to reveal all mutually unbiased bases in dimension six," arXiv:2611.06917, 2026 (preprint, pending peer review).
