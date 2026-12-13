---
id: mahler-volume-product
title: Mahler's Conjecture on the Volume Product of Symmetric Convex Bodies
summary: The product of the volumes of a symmetric convex body and its polar is conjectured to be smallest for the cube. This is proved in dimensions two and three, and for special classes of bodies, but open from dimension four. It is tied to entropy bounds for log-concave distributions.
status: attempted
category: entropy-inequalities
posed_by: Kurt Mahler
posed_year: 1939
tags: [convex-geometry, volume-product, log-concave, entropy-inequalities]
lean_status: pending
---

## Statement

A **convex body** $K \subset \mathbb{R}^n$ is a compact convex set with non-empty interior; it is
**origin-symmetric** if $K = -K$. Its **polar body** is
$$K^\circ = \{ y \in \mathbb{R}^n : \langle x, y \rangle \le 1 \ \text{for all } x \in K \},$$
and its **Mahler volume product** is
$$P(K) = \operatorname{vol}_n(K)\,\operatorname{vol}_n(K^\circ),$$
which is invariant under invertible linear maps of $\mathbb{R}^n$. The hypercube $[-1,1]^n$ and the
cross-polytope $B_1^n$ both have $P = 4^n / n!$.

**Mahler's conjecture (symmetric case).** For every $n \ge 1$ and every origin-symmetric convex body
$K \subset \mathbb{R}^n$,
$$P(K) \ge \frac{4^n}{n!}.$$

The conjecture is proved for $n \le 3$. **Prove or disprove it for every $n \ge 4$.** A
counterexample in a single dimension $n \ge 4$ disproves it; a proof for $n = 4$ alone would be a
major partial result.

## Background

Mahler posed the problem in 1939 while studying the geometry of numbers, where the volume product
controls the successive minima of a lattice relative to a body and its dual. The opposite
inequality is the Blaschke–Santaló inequality, whose extremizers are ellipsoids; Mahler's
conjecture asks for the matching minimum, and the conjectured minimizers are the cube, the
cross-polytope and, more generally, all Hanner polytopes.

The connection to information theory runs through log-concave measures. The volume product is
the functional analogue of a duality between a log-concave density and its Legendre (polar) dual,
and bounds on $P(K)$ translate into bounds on the sum of differential entropies of dual
log-concave densities (Bourgain–Milman 1987; Bobkov–Madiman 2011). Reverse entropy power and
Bourgain–Milman-type inequalities are standard tools in high-dimensional entropy inequalities.

**Related questions.** (a) The **non-symmetric** conjecture: for every convex body $K$ with the
Santaló point (or centroid) at the origin, $P(K) \ge (n+1)^{n+1}/(n!)^2$, attained by the simplex.
(b) Improve the asymptotic base: show $P(K) \ge c^n\,4^n/n!$ with some constant $c > \pi/4$.
(c) Settle the case $n = 4$.

## What is known

- **Upper bound (Blaschke–Santaló inequality, 1949):** $P(K) \le \operatorname{vol}(B_2^n)^2$, with
  equality if and only if $K$ is an ellipsoid.
- **Bourgain–Milman (1987):** $P(K) \ge c^n\,4^n/n!$ for a universal constant $c > 0$.
- **Kuperberg (2008):** $P(K) \ge (\pi/4)^n\,4^n/n! = \pi^n/n!$, i.e. the constant $c = \pi/4
  \approx 0.7854$. For every $n \ge 4$ an exponential gap of $(4/\pi)^n$ remains between this
  bound and the conjectured $4^n/n!$.
- **Dimension 2:** proved by Mahler (1939).
- **Dimension 3:** proved by Iriyeh and Shibata (2020); a simplified proof is due to
  Fradelizi, Hubard, Meyer, Roldán-Pensado and Zvavitch (2024).
- **Special classes in all dimensions:** unconditional bodies (Saint Raymond 1981) and zonoids
  (Reisner 1986).
- **Unrefereed claim (late 2026):** a manuscript in the `openai/math` repository (Family 087,
  September 22, 2026) claims a proof of the symmetric Mahler conjecture for all $n$, including the Hanner
  equality case, with Lean formalization (theorems `mahler_symmetric`, `mahler_dim_four`). A
  [2026-12-12 static audit](../attempts/mahler-volume-product/2026-12-12-claude-opus-5-5-lens-audit.md) found its formal
  statement faithful and no `sorry`/`axiom`/`native_decide` in 243 files (28,853 lines, Mathlib-only imports), but the
  formal proof has not been independently built and replayed. The audit also gives a short argument-principle proof of the
  key bound $S\ge1+\mathbb E N\ge1$ for bodies with $d+1$ facet pairs (the inequality is due to Karasev 2021). See also
  [codex-new-r1-d](../attempts/mahler-volume-product/2026-12-12-codex-new-r1-d.md). Independent peer review and verification are pending; the problem
  is kept open until then.
- **Pitfall.** The minimum $4^n/n!$ is attained by *all* Hanner polytopes, which are not linearly
  equivalent to one another and have sharp corners. The minimizers are therefore not unique, unlike
  the ellipsoids in Blaschke–Santaló, and this obstructs naive local perturbation or uniqueness
  arguments.

## References

- J. Bourgain and V. D. Milman, "New volume ratio properties for convex symmetric bodies in
  $\mathbb{R}^n$," Invent. Math., 1987.
- G. Kuperberg, "From the Mahler conjecture to Gauss linking integrals," Geom. Funct. Anal., 2008.
- H. Iriyeh and M. Shibata, "Symmetric Mahler's conjecture for the volume product in the
  3-dimensional case," Duke Math. J., 2020.
- S. G. Bobkov and M. Madiman, "Dimensional behaviour of entropy and information," C. R. Math.,
  2011.
