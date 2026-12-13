---
id: optimal-lattice-quantizer-e8
title: Is E8 the Optimal Lattice Quantizer in Eight Dimensions?
summary: A lattice quantizer rounds each point to the nearest lattice point, and its quality is measured by the normalized mean-squared error. Conway and Sloane conjectured that the E8 lattice is the best such quantizer in eight dimensions, and the Leech lattice in 24. No dimension above four is settled.
status: attempted
category: source-coding
posed_by: John Conway and Neil Sloane
posed_year: 1982
tags: [source-coding, lattice-quantization, normalized-second-moment, e8-lattice, leech-lattice, discrete-geometry]
lean_status: pending
---

## Statement

For a full-rank lattice $\Lambda \subset \mathbb R^d$ let $V(\Lambda) = \{x \in \mathbb R^d : \|x\| \le \|x - \lambda\| \ \forall \lambda \in \Lambda\}$
be its Voronoi cell, of volume $\det \Lambda$. The **normalized second moment** (dimensionless quantization constant) is
$$
G(\Lambda) = \frac{1}{d \, (\det \Lambda)^{1 + 2/d}} \int_{V(\Lambda)} \|x\|^2 \, dx ,
$$
which is invariant under scaling and orthogonal maps. Let $G_d^{\mathrm{lat}} = \inf_{\Lambda \subset \mathbb R^d} G(\Lambda)$ over
full-rank lattices.

**Conjecture (Conway–Sloane 1982).** For $d = 8$, $G_8^{\mathrm{lat}} = G(E_8) = \frac{929}{12960} \approx 0.071682$; that is,
$G(\Lambda) \ge G(E_8)$ for every full-rank lattice $\Lambda \subset \mathbb R^8$, with equality only for lattices similar to
$E_8$ (rotations and scalings of $E_8$).

Prove or disprove the conjecture.

## Background

The normalized second moment measures the mean-squared error of a lattice used as a uniform vector quantizer at high
resolution, and also the shaping gain of lattice codes. It is the quantization counterpart of the packing density:
$E_8$ and the Leech lattice $\Lambda_{24}$ are the densest packings in their dimensions (Viazovska 2016; Cohn et al. 2017), and
Conway and Sloane conjectured that they are also the best lattice quantizers there. Optimality among lattices is proved
only for $d \le 3$, and for $d = 4$ by a 2026 computer-certified preprint. The modular-form linear-programming methods that
settled sphere packing in dimensions 8 and 24 do not apply directly to the Voronoi-cell integral $G(\Lambda)$.

The catalog entry `gersho-conjecture-quantization` asks for the optimal quantizer among all (not necessarily lattice)
partitions in three dimensions; this entry asks about lattices in dimension 8. Sphere-packing and kissing-number questions
are `sphere-packing-density-exponent` and `kissing-number-high-dim`.

**Related questions.**
- The Leech lattice conjecture: $G_{24}^{\mathrm{lat}} = G(\Lambda_{24}) \approx 0.065771$.
- Determine $G_d^{\mathrm{lat}}$ and the optimal lattices for $d = 5$ (is $D_5^*$ optimal?) and every $d \ge 5$.

## What is known

- **Small dimensions.** Optimality among lattices is proved for $d = 1$ ($\mathbb Z$), $d = 2$ (hexagonal $A_2$, Fejes Tóth 1959)
  and $d = 3$ (body-centred cubic $A_3^*$, Barnes–Sloane 1983). Extensions of the $d = 3$ result to all $L_p$ norms $p \ge 1$
  appear in October–November 2026 preprints (Bourne–Cagnetti–Roper, arXiv:2610.39705; Luo, arXiv:2611.09523; unrefereed).
- **$d = 4$.** Liu (October 2026, arXiv:2611.00100, preprint, unrefereed) announced a computer-certified proof that $D_4$ is
  optimal, with $G(D_4) = \frac{13}{120\sqrt2} \approx 0.076603$.
- **Lower bound.** For $d \ge 5$, the sphere bound $G_d^{\mathrm{lat}} > G(S_d)$ holds, where $S_d$ is the ball of the same volume
  (Conway–Sloane 1982). Liu (arXiv:2611.00100) strictly improves it via concavity of Voronoi-facet solid angles.
- **New best lattices.** Agrell and Allen (2023, IEEE Trans. Inf. Theory) and Pook-Kolb, Agrell and Allen (2023–2024,
  arXiv:2312.00481, arXiv:2411.19250) constructed glued and parametric lattices beating the Coxeter–Todd lattice $K_{12}$ in
  $d = 12$ and the best previous lattices in $d = 13, 14$.
- **Open.** No rigorous proof of global lattice optimality exists for any $d \ge 5$, including $D_5^*$ in $d = 5$, $E_8$ in $d = 8$
  and $\Lambda_{24}$ in $d = 24$ (source entry).
- **Pitfalls.** The best packing lattice is not always the best quantizing lattice: $A_3^*$ versus $D_3$ in three dimensions, and
  the $d = 12$ lattices that beat $K_{12}$ (Agrell–Allen; Pook-Kolb–Agrell–Allen). Distinguish local extrema (extreme or
  perfect forms) from global minimizers across all secondary Voronoi cones.

## References

- J. H. Conway and N. J. A. Sloane, "Voronoi regions of lattices, second moments of polytopes, and quantization," IEEE Trans. Inf. Theory, 1982.
- E. S. Barnes and N. J. A. Sloane, "The optimal lattice quantizer in three dimensions," SIAM J. Algebraic Discrete Methods, 1983.
- E. Agrell and B. Allen, "On the best lattice quantizers," IEEE Trans. Inf. Theory, 2023 (arXiv:2202.09605).
- D. Pook-Kolb, E. Agrell, and B. Allen, "Parametric lattices are better quantizers in dimensions 13 and 14," arXiv:2411.19250, 2024.
- T. Liu, "Optimality of the $D_4$ lattice quantizer," arXiv:2611.00100, 2026 (preprint, unrefereed).
