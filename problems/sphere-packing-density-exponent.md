---
id: sphere-packing-density-exponent
title: Exponential Growth Rate of the Sphere-Packing Density in High Dimensions
summary: The densest packing of equal balls in n-dimensional space covers a fraction of space that shrinks exponentially in n. The exponent lies between minus one and about minus 0.599 bits per dimension, a gap that has stood for nearly fifty years. What is the true exponent?
status: attempted
category: coding-theory
posed_by: Hermann Minkowski; Grigorii A. Kabatiansky and Vladimir I. Levenshtein
posed_year: 1978
tags: [coding-theory, sphere-packing, lattices, euclidean-codes, linear-programming-bound]
lean_status: pending
---

## Statement

For $n \ge 1$, a **sphere packing** in $\mathbb{R}^n$ is a union of open balls of equal radius with
pairwise disjoint interiors. Its density is
$\limsup_{r \to \infty} \mathrm{vol}(P \cap B_r) / \mathrm{vol}(B_r)$, where $B_r$ is the ball of
radius $r$ centred at the origin. Let $\Delta_n$ be the supremum of the densities of sphere packings in
$\mathbb{R}^n$, and $\Delta_n^{\mathrm{lat}}$ the supremum over lattice packings. Define
$$c_+ = \limsup_{n \to \infty} \frac{1}{n}\log_2 \Delta_n, \qquad c_- = \liminf_{n \to \infty} \frac{1}{n}\log_2 \Delta_n.$$

It is known that $-1 \le c_- \le c_+ \le -0.5990\ldots$.

**Problem.** Determine whether $c_+ = c_-$ and find the common value. An answer is a proof that the limit
$\lim_n \frac1n \log_2 \Delta_n$ exists together with its exact value. In particular, either of the
following would be a landmark partial answer: $c_- > -1$ (some $\varepsilon > 0$ with
$\Delta_n \ge 2^{-(1-\varepsilon)n}$ for all large $n$), or $c_+ < -0.5990\ldots$ (an improvement of the
Kabatiansky–Levenshtein exponent).

## Background

The density of the best sphere packing measures how efficiently points can be placed in Euclidean
space with a given minimum distance. In information theory it is the ultimate coding gain of
Euclidean codes for the additive white Gaussian noise channel at high signal-to-noise ratio. Exact
values are known only in a handful of dimensions, and in high dimensions even the exponential rate is
unknown: the random-lattice lower bound of Minkowski–Hlawka and the Kabatiansky–Levenshtein upper bound
differ by a constant factor in the exponent.

The problem is the Euclidean analogue of the binary rate–distance question
(catalog entry `gilbert-varshamov-binary`), and it is closely tied to the kissing-number exponent
(catalog entry `kissing-number-high-dim`), which concerns spherical codes rather than packing density.

**Related questions.** (i) Determine the exponent for lattice packings,
$\lim_n \frac1n\log_2\Delta_n^{\mathrm{lat}}$, and whether it equals that for general packings.
(ii) Decide whether the Cohn–Elkies linear programming bound itself improves on the exponent
$-0.5990\ldots$ in high dimensions.

## What is known

- **Exact values.** $\Delta_n$ is known only for $n \in \{1, 2, 3, 8, 24\}$; dimension 3 is the Kepler
  conjecture (Hales 2005), and in dimensions 8 and 24 the
  $E_8$ and Leech lattices are optimal (Viazovska 2017; Cohn–Kumar–Miller–Radchenko–Viazovska 2017).
- **Lower bounds.** Minkowski–Hlawka gives $\Delta_n^{\mathrm{lat}} \ge 2^{-n}$; Rogers (1947) and
  Ball (1992) improved this to $\Omega(n \cdot 2^{-n})$. Campos, Jenssen, Michelen and Sahasrabudhe
  (2023) obtained $\Delta_n \ge (1 - o(1))\frac{n\log n}{2^{n+1}}$ with non-lattice packings built from
  independent sets in graphs, the first asymptotic-growth improvement in 75 years. All of these keep
  $c_- \ge -1$ and no better exponent. The catalog entry `kissing-number-high-dim` also records
  Klartag's lattice-packing bound $\Delta_n^{\mathrm{lat}} \ge c\, n^2 2^{-n}$ (arXiv:2504.05042), again a
  polynomial improvement only.
- **Upper bound.** Kabatiansky and Levenshtein (1978) proved $c_+ \le -0.5990\ldots$. The Cohn–Elkies
  (2003) linear programming bound matches this exponent up to constants.
- **Pitfalls.** Keep lattice packings ($\Delta_n^{\mathrm{lat}}$) and general packings ($\Delta_n$)
  apart: the Campos et al. (2023) packings are non-lattice, whereas the Minkowski, Rogers, Vance and
  Venkatesh bounds are for lattices.

## References

- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," Probl.
  Peredachi Inf., 1978.
- C. A. Rogers, "Existence theorems in the geometry of numbers," Ann. of Math., 1947.
- K. Ball, "A lower bound for the optimal density of lattice packings," Int. Math. Res. Not., 1992.
- H. Cohn and N. Elkies, "New upper bounds on sphere packings I," Ann. of Math., 2003.
- T. C. Hales, "A proof of the Kepler conjecture," Ann. of Math., 2005.
- M. S. Viazovska, "The sphere packing problem in dimension 8," Ann. of Math., 2017.
- H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, "The sphere packing problem in
  dimension 24," Ann. of Math., 2017.
- M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, "A new lower bound for sphere packing,"
  arXiv, 2023.
- B. Klartag, "Lattice packing of spheres in high dimensions using a stochastically evolving
  ellipsoid," arXiv:2504.05042, 2025.
