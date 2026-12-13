---
id: hadamard-conjecture
title: The Hadamard Matrix Conjecture
summary: A Hadamard matrix is a square matrix of plus and minus ones whose rows are mutually orthogonal; its rows give optimal binary codes. Such matrices can exist only in orders 1, 2 and multiples of 4. Does one exist for every multiple of 4? The smallest open order is now 2396.
status: attempted
category: coding-theory
posed_by: Jacques Hadamard; Raymond Paley
posed_year: 1933
tags: [coding-theory, hadamard-matrices, combinatorial-designs, plotkin-bound]
lean_status: pending
---

## Statement

A **Hadamard matrix** of order $n$ is a matrix $H \in \{-1, +1\}^{n \times n}$ with
$H H^{\top} = n I_n$. If one exists then $n \in \{1, 2\}$ or $n \equiv 0 \pmod 4$.

**Hadamard Conjecture.** Prove or disprove: for every positive integer $n$ with $n \equiv 0 \pmod 4$,
a Hadamard matrix of order $n$ exists.

## Background

Hadamard (1893) studied these matrices as the extremal case of his determinant inequality, and Paley
(1933) built the first large families and conjectured existence for every order divisible by 4. In
coding theory a Hadamard matrix of order $n$ is equivalent to an optimal binary code: its rows and
their negations form a code of length $n$, size $2n$ and minimum Hamming distance $n/2$, which meets the
Plotkin bound. Hadamard matrices also underlie Reed–Muller and simplex codes, orthogonal designs,
Walsh–Hadamard transforms and many combinatorial designs.

**Related questions.** (i) Construct a Hadamard matrix of order 2396, the smallest open order after
the 2026 constructions. (ii) Decide whether, for every odd $m$, a Hadamard matrix of order $2^t m$
exists with $t = 2$; Craigen's asymptotic theorem gives $t = O(\log m)$.

## What is known

- **Necessary condition.** $n \in \{1, 2\} \cup 4\mathbb{Z}_{>0}$ is elementary (Hadamard 1893;
  Paley 1933).
- **Infinite families.** Sylvester's construction gives all orders $2^k$; Paley's constructions give
  orders $p^m + 1$ and $2(p^m + 1)$ for odd prime powers $p^m$ (with the appropriate congruence
  conditions); further families come from Williamson, Goethals–Seidel and Turyn constructions
  (Horadam 2007).
- **Asymptotic existence.** For every odd $m$, a Hadamard matrix of order $2^t m$ exists for some
  $t = O(\log m)$ (Craigen 1995).
- **Small orders.** Kharaghani and Tayfeh-Rezaie (2005) constructed a Hadamard matrix of order 428,
  leaving 668 as the smallest open order for two decades. In August 2026 Alpöge, Voinov and
  Reynolds-Haertle announced constructions for order 668 and for all twelve remaining previously open
  orders below 2000; these are verified in the survey of Egan, Kotsireas, London and Ó Catháin
  (arXiv:2610.27175, 2026). The smallest open order is now $n = 2396$.
- **Open gap.** No infinite construction covers all orders $4k$.
- **Pitfalls.** Order 668 and all remaining orders below 2000 were closed in August–November 2026 and
  must not be cited as open. Williamson-type matrices alone cannot prove the conjecture: Đoković (1993)
  proved that no Williamson matrices exist for order $4 \times 35 = 140$, and later for
  $4 \times 47$, $4 \times 53$ and $4 \times 59$.

## References

- J. Hadamard, "Résolution d'une question relative aux déterminants," Bull. Sci. Math., 1893.
- R. E. A. C. Paley, "On orthogonal matrices," J. Math. Phys., 1933.
- D. Ž. Đoković, "Williamson matrices of order 4n for n = 33, 35, 39," Discrete Math., 1993.
- R. Craigen, "Signed groups, sequences, and the asymptotic existence of Hadamard matrices," J. Combin.
  Theory Ser. A, 1995.
- H. Kharaghani and B. Tayfeh-Rezaie, "A Hadamard matrix of order 428," J. Combin. Des., 2005.
- K. J. Horadam, *Hadamard Matrices and Their Applications*, Princeton Univ. Press, 2007.
- Egan, Kotsireas, London, and Ó Catháin, "Recent progress in the construction of
  Hadamard matrices," arXiv:2610.27175, 2026.
