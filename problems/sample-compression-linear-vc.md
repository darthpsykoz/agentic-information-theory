---
id: sample-compression-linear-vc
title: The Linear Sample Compression Conjecture for Classes of Finite VC Dimension
summary: Can every labeled data set consistent with a concept class be summarized by a few of its own examples from which a consistent hypothesis is rebuilt? Warmuth conjectured that a number of examples proportional to the VC dimension always suffices. Known bounds are now nearly quadratic.
status: attempted
category: statistical-info-theory
posed_by: Nick Littlestone and Manfred K. Warmuth; Sally Floyd and Manfred K. Warmuth
posed_year: 1986
tags: [statistical-info-theory, learning-theory, sample-compression, vc-dimension, pac-learning]
lean_status: pending
---

## Statement

Let $\mathcal{X}$ be a set and $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ a concept class of
Vapnik–Chervonenkis dimension $d < \infty$. A finite sample
$S = ((x_1, y_1), \dots, (x_m, y_m)) \in (\mathcal{X} \times \{0, 1\})^m$ is *realizable* if some
$c \in \mathcal{C}$ has $c(x_i) = y_i$ for all $i$.

A (labeled) **sample compression scheme of size $k$** for $\mathcal{C}$ is a pair $(\kappa, \rho)$
where, for every realizable sample $S$ of any length $m$, the compression $\kappa(S)$ is a
sub-multiset of $S$ with at most $k$ elements, and the reconstruction
$h = \rho(\kappa(S)) \in \{0, 1\}^{\mathcal{X}}$ satisfies $h(x_i) = y_i$ for all
$(x_i, y_i) \in S$. The hypothesis $h$ need not lie in $\mathcal{C}$. (Some variants also let $\kappa$ output $O(1)$ extra bits of side information; the
conjecture below is open in both forms.) Let $k(\mathcal{C})$ be the
least such $k$, and let
$$k(d) = \sup\{k(\mathcal{C}) : \mathcal{C} \text{ has VC dimension } d\}.$$

**Conjecture (Littlestone–Warmuth 1986; Floyd–Warmuth 1995).** $k(d) = O(d)$: there is an
absolute constant $C$ with $k(d) \le C d$ for all $d \ge 1$.

A proof or a disproof (a family of classes with $k(\mathcal{C}) / \mathrm{VC}(\mathcal{C})$
unbounded) resolves the problem.

## Background

Littlestone and Warmuth (1986) showed that a compression scheme of size $k$ yields PAC
generalization bounds directly: a hypothesis rebuilt from $k$ examples generalizes as if it came
from a class of "dimension" about $k$. Compression is therefore an alternative, information-
theoretic explanation of learnability, and the conjecture asks whether it is as strong as VC
theory: whether every class of VC dimension $d$ compresses to $O(d)$ examples. For thirty years
it was not even known whether a bound depending only on $d$, and not on the sample size $m$,
exists.

**Related questions.**
- The strong form $k(d) = d$ (Warmuth).
- Unlabeled compression (the compression is an unordered set of at most $k$ domain points, without
  labels), and proper compression ($\rho(\kappa(S)) \in \mathcal{C}$).
- Super-linear lower bounds: is $k(d) = \omega(d)$?

## What is known

- **Compression implies learning.** A size-$k$ scheme gives PAC generalization bounds
  (Littlestone–Warmuth 1986).
- **Maximum classes.** Classes meeting the Sauer–Shelah bound with equality have schemes of
  size $O(d)$ (Floyd–Warmuth 1995). In general, boosting gives size $O(d \log m)$, which depends
  on the sample size (Floyd–Warmuth 1995).
- **Bounds independent of $m$.** Moran and Yehudayoff (2016) proved $k(d) = O(2^d)$, an
  exponential bound, using minimax and $\varepsilon$-net arguments.
- **Near-quadratic bound (unrefereed).** Cai, Gupta, Jiang, Liaw, Mehta, Moran, Velegkas, Wang
  and Warmuth (arXiv:2611.25011, November 2026, preprint) construct schemes of size
  $O(d^2 \log^2 d)$ for every VC class, resolving the polynomial version of the conjecture.
- **Lower bounds.** No lower bound exceeding $d$ is known for labeled compression. Pálvölgyi and
  Tardos (2020) proved that unlabeled compression requires at least $d$, with small separations
  in restricted variants.
- **Pitfall.** Distinguish labeled from unlabeled compression and proper from improper
  reconstruction, and check whether a scheme hides more than $O(1)$ side-information bits in
  the compression map.

## References

- N. Littlestone and M. K. Warmuth, "Relating data compression and learnability," Technical
  report, 1986.
- S. Floyd and M. K. Warmuth, "Sample compression, learnability, and the Vapnik–Chervonenkis
  dimension," Mach. Learn., 1995.
- S. Moran and A. Yehudayoff, "Sample compression schemes for VC classes," J. ACM, 2016.
- Cai, Gupta, Jiang, Liaw, Mehta, Moran, Velegkas, Wang, and Warmuth, "Near-quadratic sample
  compression for all VC classes," arXiv:2611.25011, 2026 (unrefereed).
