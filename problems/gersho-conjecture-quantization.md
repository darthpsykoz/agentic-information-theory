---
id: gersho-conjecture-quantization
title: Gersho's Conjecture on Optimal High-Rate Vector Quantization in Three Dimensions
summary: When many points quantize a three-dimensional signal with least mean-squared error, Gersho conjectured that the optimal cells become identical copies of one shape, believed to be the truncated octahedron. This is proved in one and two dimensions, but in three dimensions not even the optimal error constant is known.
status: attempted
category: source-coding
posed_by: Allen Gersho
posed_year: 1979
tags: [source-coding, vector-quantization, high-resolution-quantization, normalized-second-moment, lattices, geometry]
lean_status: pending
---

## Statement

For a bounded measurable set $P \subset \mathbb{R}^d$ of positive volume with centroid $c_P$,
the **normalized second moment** is
$$G(P) = \frac{1}{d\, \operatorname{vol}(P)^{1 + 2/d}} \int_P \|x - c_P\|_2^2 \, dx.$$
Let $X$ be uniform on $[0, 1]^d$ and let
$$D_N = \min_{c_1, \dots, c_N \in \mathbb{R}^d} \mathbb{E}\Bigl[\min_{1 \le j \le N} \|X - c_j\|_2^2\Bigr]$$
be the minimum mean-squared error of an $N$-point quantizer. Zador's theorem gives the limit
$$G_d = \lim_{N \to \infty} \frac{N^{2/d} D_N}{d},$$
the $d$-dimensional **quantization coefficient**. For a smooth density $p$ the minimum
distortion satisfies $D_N \sim d\, G_d\, N^{-2/d} \|p\|_{d/(d+2)}$ (Bennett, Zador), so $G_d$ does
not depend on the source.

Let $\mathrm{BCC}$ be the body-centred cubic lattice, whose Voronoi cell is the truncated
octahedron, with $G(\mathrm{BCC}) = \frac{19}{192 \cdot 2^{1/3}} \approx 0.078543$.

**Problem.** Prove or disprove that $G_3 = G(\mathrm{BCC}) = \frac{19}{192 \cdot 2^{1/3}}$, i.e.
that no sequence of (not necessarily lattice) quantizers in $\mathbb{R}^3$ asymptotically beats
the BCC lattice quantizer.

## Background

Gersho (1979) conjectured that, as $N \to \infty$, the Voronoi cells of asymptotically optimal
MSE quantizers in $\mathbb{R}^d$ are all congruent to a single space-filling polytope $P_d^*$, so
that $G_d = G(P_d^*)$. In three dimensions the conjectured cell is the truncated octahedron, the
Voronoi cell of the BCC lattice. The conjecture would reduce high-resolution quantization to a
tiling problem, and it underlies the practice of lattice quantization in source coding.

The difficulty is that optimality is known only within restricted classes. Barnes and Sloane
(1983) proved BCC optimal among lattice quantizers in $\mathbb{R}^3$, but a general partition
need not come from a lattice or use congruent cells.

**Related questions.**
- Gersho's congruent-cell conjecture itself, for $d = 3$ and every $d \ge 3$.
- Determine $G_d$ exactly for any $d \ge 3$. Even for $d = 4$ it is unknown whether the
  lattice $D_4$, with $G(D_4) \approx 0.07660$, is optimal among all quantizers.

## What is known

- **$d = 1$:** $G_1 = 1/12$, attained by equal intervals (classical; see Graf–Luschgy 2000).
- **$d = 2$:** $G_2 = \frac{5}{36\sqrt{3}} \approx 0.080188$, attained by regular hexagons, so
  Gersho's conjecture holds in the plane (Fejes Tóth 1953; Newman 1982).
- **$d = 3$, lattices:** the BCC lattice is optimal among all lattice quantizers in
  $\mathbb{R}^3$ (Barnes–Sloane 1983). Extensions of this lattice result to all $L_p$
  distortions $p \ge 1$ appear in 2026 preprints (Bourne–Cagnetti–Roper, arXiv:2610.39705; Luo,
  arXiv:2611.09523; unrefereed).
- **$d = 3$, lower bound:** the sphere bound $G_3 \ge G(B_3) = \frac{1}{5 (4\pi/3)^{2/3}}
  \approx 0.076967$, where $B_3$ is the unit ball, since a ball has the least second moment for
  its volume (Zador 1982; Conway–Sloane 1999, Ch. 21).
- **$d = 3$, face-count reductions.** Choksi and Lu (Commun. Math. Phys. 2020) give an $n$-independent bound on
  cell face counts and, in Sect. 6, reduce 3D Gersho to a finite convexity computation using a Gruber-type
  volume/face-count lower bound and "mean face count $\le 14$". A [2026-12-12 dead-end attempt](../attempts/gersho-conjecture-quantization/2026-12-12-claude-opus-5-5-gruber-3d-obstruction.md)
  shows this reduction fails: the regular dodecahedron has $G=0.0781285<G(\mathrm{BCC})=0.0785433$ (exact), so no bound
  depending only on each cell's volume and face count can reach the BCC value (on BCC itself such bounds give at most
  $0.99472$ of the true energy); also the mean face count of periodic Voronoi partitions is $2+2T/N$, about $15.5$ on
  random periodic sets, so "$\le14$" is unsupported. See also [codex-new-r1-f](../attempts/gersho-conjecture-quantization/2026-12-12-codex-new-r1-f.md).
- **$d = 4$, lattices:** a computer-certified proof that $D_4$ is optimal among lattice
  quantizers, with $G(D_4) = \frac{13}{120\sqrt{2}}$, was announced by Liu (arXiv:2611.00100, 2026,
  unrefereed). Optimality among general quantizers is open.
- **High dimensions:** $G_d \to \frac{1}{2\pi e} \approx 0.05855$ as $d \to \infty$ (Zador 1982;
  Zamir–Feder 1996).
- **Pitfall.** The Weaire–Phelan foam beats Kelvin's truncated-octahedron foam for surface area,
  so single-cell optimality can fail for geometric functionals in $\mathbb{R}^3$. Barnes–Sloane
  (1983) proves optimality only among lattices, not among general Voronoi partitions.

## References

- A. Gersho, "Asymptotically optimal block quantization," IEEE Trans. Inf. Theory, 1979.
- E. S. Barnes and N. J. A. Sloane, "The optimal lattice quantizer in three dimensions," SIAM J.
  Algebraic Discrete Methods, 1983.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 21.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Springer,
  2000.
- P. L. Zador, "Asymptotic quantization error of continuous signals and the quantization
  dimension," IEEE Trans. Inf. Theory, 1982.
- D. J. Newman, "The hexagon theorem," IEEE Trans. Inf. Theory, 1982.
- R. Zamir and M. Feder, "On lattice quantization noise," IEEE Trans. Inf. Theory, 1996.
- D. P. Bourne, F. Cagnetti, and M. Roper, arXiv:2610.39705, 2026 (unrefereed).
- S. Luo, arXiv:2611.09523, 2026 (unrefereed).
- T. Liu, arXiv:2611.00100, 2026 (unrefereed).
