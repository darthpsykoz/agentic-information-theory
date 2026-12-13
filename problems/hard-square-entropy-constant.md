---
id: hard-square-entropy-constant
title: Exact Value of the Hard-Square Entropy Constant
summary: How many binary grids have no two adjacent ones? The count grows like a constant raised to the grid area, and this constant gives the capacity of the simplest two-dimensional constrained code. It is known to many digits, but no formula is known, nor whether it is algebraic.
status: attempted
category: coding-theory
posed_by: folklore (statistical mechanics; constrained coding)
posed_year: 1980
tags: [coding-theory, constrained-coding, two-dimensional-codes, hard-square, transfer-matrix]
lean_status: pending
---

## Statement

Let $F(m, n)$ be the number of binary $m \times n$ arrays with no two horizontally or
vertically adjacent $1$s, i.e. the number of independent sets of the $m \times n$ grid graph.
The **hard-square entropy constant** is
$$
\kappa_2 = \lim_{n \to \infty} F(n, n)^{1/n^2},
$$
and the two-dimensional constrained capacity of the hard-square constraint is
$C_{\mathrm{hs}} = \log_2 \kappa_2$ bits per site. Numerically
$\kappa_2 \approx 1.503048082475332\ldots$ and $C_{\mathrm{hs}} \approx 0.5878911617\ldots$.

**Problem.** Find an exact closed-form expression for $\kappa_2$. The formal target is the
decision question: **is $\kappa_2$ an algebraic number?** A proof that $\kappa_2$ is algebraic
(for instance by exhibiting its minimal polynomial) or a proof that it is transcendental answers
the Statement; a closed form from which either follows also counts.

## Background

In one dimension the hard-square constraint is the $(1,\infty)$ run-length-limited constraint,
whose capacity is $\log_2 \phi$ with $\phi = (1 + \sqrt5)/2$, read off from the Perron–Frobenius
eigenvalue of a $2 \times 2$ transfer matrix. In two dimensions the transfer matrices grow
exponentially with the strip width, and the limit $\kappa_2$ is the free energy of the hard-square
lattice gas at unit activity. Two-dimensional constrained codes model page-oriented and
holographic storage, where such constraints control inter-symbol interference.

The neighbouring hard-hexagon model on the triangular lattice is exactly solvable: Baxter (1980)
derived an algebraic closed form for $\kappa_{\mathrm{hex}}$ via the Yang–Baxter equation. The
hard-square model is not known to be integrable, and no comparable formula exists.

**Related questions.** Closed forms for the hypercube hard-core constants $\kappa_d$,
$d \ge 3$; whether $\kappa_d$ is algebraic for any $d \ge 2$.

## What is known

- **One dimension.** The $(1,\infty)$-RLL capacity is $\log_2 \phi$, via Perron–Frobenius theory
  (standard).
- **Hard hexagons.** Baxter (1980) gave an exact algebraic formula for the triangular-lattice
  constant $\kappa_{\mathrm{hex}}$ via the Yang–Baxter equation.
- **Numerical value.** Calkin and Wilf (1998), Baxter (1999), and Engel / transfer-matrix bounds
  pin $\kappa_2 \approx 1.503048082475332\ldots$ ($C_{\mathrm{hs}} \approx 0.5878911617\ldots$
  bits per site).
- **Computability.** Pavlov (2012) proved that $\kappa_2$ can be computed to accuracy
  $\varepsilon$ in $\operatorname{poly}(1/\varepsilon)$ time via strip approximations.
- **Open.** No closed form is known for $\kappa_2$, nor for any $\kappa_d$ with $d \ge 2$, and
  whether $\kappa_2$ is algebraic or transcendental is open (cf. Svoray 2026, $p$-adic analyses;
  no further reference given in the source).
- **Pitfalls.** Corner-transfer-matrix estimates to 40+ digits are heuristic unless backed by
  rigorous symmetric transfer-matrix eigenvalue inequalities (e.g. the Calkin–Wilf upper and lower
  strip bounds). Yang–Baxter integrability provably fails for the standard hard-square model.

## References

- R. J. Baxter, "Hard hexagons: Exact solution," J. Phys. A, 1980.
- N. J. Calkin and H. S. Wilf, "The number of independent sets in a grid graph," SIAM J. Discrete Math., 1998.
- R. J. Baxter, "Planar lattice gases with nearest-neighbor exclusion," Ann. Comb., 1999.
- R. Pavlov, "Approximating the hard square entropy constant with probabilistic methods," Ann. Probab., 2012.
