---
id: standard-simplex-conjecture
title: The Standard Simplex Conjecture (Plurality Is Stablest for q ≥ 3)
summary: Split Gaussian space into q equal-measure parts so that two correlated Gaussian points most often land in the same part. For two parts the answer is a half-space. For q ≥ 3 parts the conjectured answer is the cones of a regular simplex, open beyond small correlations for q = 3.
status: attempted
category: entropy-inequalities
posed_by: Isaksson and Mossel
posed_year: 2012
tags: [entropy-inequalities, noise-stability, gaussian-isoperimetry, boolean-functions, hardness-of-approximation]
lean_status: pending
---

## Statement

Let $q \ge 3$ and $n \ge q - 1$. Let $\gamma_n$ be the standard Gaussian measure on
$\mathbb{R}^n$. For $\rho \in (-1,1)$, let $(X, Y)$ be a pair of standard Gaussian vectors
in $\mathbb{R}^n$ with $\mathbb{E}[X_i Y_j] = \rho\,\delta_{ij}$ ($\rho$-correlated
coordinatewise). A **balanced $q$-partition** is a measurable partition
$\{A_1, \dots, A_q\}$ of $\mathbb{R}^n$ with $\gamma_n(A_i) = 1/q$ for every $i$. Its
**noise stability** is
$$\mathrm{Stab}_\rho(A_1, \dots, A_q) = \sum_{i=1}^q \mathbb{P}(X \in A_i,\ Y \in A_i).$$
Let $z_1, \dots, z_q \in \mathbb{R}^{q-1}$ be the vertices of a regular simplex centred
at the origin, and let the **simplex partition** be
$S_i = \{x \in \mathbb{R}^n : \langle (x_1,\dots,x_{q-1}), z_i \rangle > \langle (x_1,\dots,x_{q-1}), z_j \rangle \ \forall j \ne i\}$,
completed by assigning the measure-zero boundaries arbitrarily. These are the $q$ Voronoi
cones of the simplex, extended by the remaining $n - q + 1$ coordinates; each has measure
$1/q$.

**Standard Simplex Conjecture (Isaksson–Mossel 2012).** For every $q \ge 3$, every
$n \ge q - 1$ and every $\rho \in (0, 1)$, every balanced $q$-partition satisfies
$$\mathrm{Stab}_\rho(A_1, \dots, A_q) \le \mathrm{Stab}_\rho(S_1, \dots, S_q).$$

Prove or disprove the conjecture. The first open case is $q = 3$ at moderate correlation
$\rho \in (\rho_0, 1)$, where $\rho_0$ is the small threshold of Heilman (2014).

## Background

For $q = 2$, Borell's (1985) Gaussian noise-stability theorem shows that half-spaces
maximize noise stability among sets of given Gaussian measure. Through the invariance
principle this yields the **Majority Is Stablest** theorem of Mossel, O'Donnell and
Oleszkiewicz (2010) for low-influence Boolean functions, which underlies the optimal
Unique-Games hardness of Max-Cut. Isaksson and Mossel (2012) proposed the $q$-part
analogue: the cones of a regular simplex maximize Gaussian noise stability among balanced
$q$-partitions. By the invariance principle, this is equivalent to **Plurality Is
Stablest** for low-influence functions $f : [q]^n \to [q]$ under the $q$-ary symmetric
noise with correlation $\rho$, which would give optimal Unique-Games hardness for
Max-$q$-Cut and related problems. The problem is the multi-part version of the
noise-stability inequalities behind the Courtade–Kumar circle of problems (see the
catalog entries `courtade-kumar-qary` and `hypercontractivity-ribbon-discrete`).

**Related questions.** (i) The negative-correlation version: for $\rho \in (-1, 0)$, do
the simplex cones *minimize* $\mathrm{Stab}_\rho$ among balanced $q$-partitions? This is
the version needed for optimal hardness of Max-$q$-Cut. (ii) The discrete Plurality Is
Stablest statement for low-influence functions $f : [q]^n \to [q]$.

## What is known

- **$q = 2$:** half-spaces maximize Gaussian noise stability for all $\rho \in (0,1)$
  (Borell 1985), giving Majority Is Stablest (Mossel, O'Donnell and Oleszkiewicz 2010).
- **$q = 3$, small correlation:** Heilman (2014, 2021) proved the conjecture for
  $q = 3$ only for sufficiently small $|\rho| < \rho_0$, and later for $\rho < 0$ in
  restricted regimes, via calculus of variations and dimension reduction.
- **The limit $\rho \to 1^-$ (perimeter version):** Milman and Neeman (2022) proved the
  Gaussian multi-bubble conjecture for $q \le n + 1$: flat simplex cones minimize Gaussian
  surface area among partitions into $q$ cells of prescribed measures. This is the
  $\rho \to 1^-$ analogue, not the finite-$\rho$ statement.
- **Open:** $q = 3$ at moderate $\rho \in (\rho_0, 1)$, and every $q \ge 4$ at every
  $\rho \in (-1,1) \setminus \{0\}$; also the discrete Plurality Is Stablest for $q \ge 3$
  (Isaksson and Mossel 2012; Heilman 2014).
- **Pitfalls.** Milman and Neeman (2022) solved the surface-area limit, not finite-$\rho$
  noise stability, where the nonlocal Ornstein–Uhlenbeck kernel replaces local mean
  curvature. The negative-$\rho$ version is the one that matters for optimal UGC hardness
  of Max-$q$-Cut.

## References

- E. Mossel, R. O'Donnell, and K. Oleszkiewicz, "Noise stability of functions with low
  influences: Invariance and optimality," Ann. of Math., 2010.
- M. Isaksson and E. Mossel, "Maximally stable Gaussian partitions with discrete
  applications," Israel J. Math., 2012.
- S. Heilman, "Low correlation noise stability of symmetric sets," Ann. Probab., 2014.
- E. Milman and J. Neeman, "The Gaussian double-bubble and multi-bubble conjectures," Ann.
  of Math., 2022.
