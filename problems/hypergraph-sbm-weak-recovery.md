---
id: hypergraph-sbm-weak-recovery
title: Weak-Recovery Threshold of the Sparse Hypergraph Stochastic Block Model
summary: In a sparse random hypergraph, groups of three or more vertices are joined more often when they share a hidden community. When can the communities be recovered better than by guessing? Efficient spectral methods work above a Kesten–Stigum threshold; whether that is the true limit is open.
status: attempted
category: statistical-info-theory
posed_by: Maria Chiara Angelini, Francesco Caltagirone, Florent Krzakala, and Lenka Zdeborová
posed_year: 2015
tags: [stochastic-block-model, hypergraphs, community-detection, kesten-stigum, phase-transitions]
lean_status: pending
---

## Statement

Fix integers $d \ge 3$ and $q \ge 2$ and constants $a > b > 0$. The **sparse $d$-uniform
hypergraph stochastic block model** $\mathrm{HSBM}(n, d, q, a, b)$ is generated as follows. The
vertex set $[n]$ is partitioned into $q$ balanced communities by a uniformly random labeling
$\sigma \in [q]^n$. Each $d$-element subset $e \subseteq [n]$ is a hyperedge independently, with
probability $a / \binom{n-1}{d-1}$ if all $d$ vertices of $e$ lie in the same community and
$b / \binom{n-1}{d-1}$ otherwise, so that the average degree is constant.

**Weak recovery** is possible if some estimator $\hat\sigma = \hat\sigma_n(\text{hypergraph})$ has
$$\liminf_{n \to \infty} \mathbb{E}\Bigl[\max_{\pi \in S_q} \tfrac1n \textstyle\sum_{v=1}^n
\mathbf 1\{\hat\sigma_v = \pi(\sigma_v)\}\Bigr] \ge \tfrac1q + \delta$$
for some $\delta > 0$.

**Problem.** For $d = 3$, $q = 2$ (and then for all $d \ge 3$, $q \ge 2$), determine exactly the
set of parameters $(a, b)$ for which weak recovery is information-theoretically possible. In
particular, prove or disprove that it coincides with the region above the Kesten–Stigum
(belief-propagation) threshold of Angelini, Caltagirone, Krzakala and Zdeborová (2015), above
which non-backtracking spectral methods are known to succeed.

## Background

For graphs ($d = 2$) and two communities, Mossel, Neeman and Sly (2015) proved that the
information-theoretic weak-recovery threshold equals the Kesten–Stigum threshold, so there is no
statistical–computational gap. For $q \ge 5$ communities in graphs a gap is known to open; see
the catalog entry `sbm-multi-community-threshold`, which treats the graph case $d = 2$ only.

Hypergraph models capture higher-order interactions. Angelini, Caltagirone, Krzakala and
Zdeborová (2015) used the cavity method to predict the belief-propagation / Kesten–Stigum
threshold for sparse hypergraphs. Whether, already for $q = 2$ and $d = 3$, the
information-theoretic threshold lies strictly below the spectral threshold is the central
open question.

**Related questions (from the source).** Determine the exact polynomial-time (Kesten–Stigum-like)
threshold in $(a, b, d, q)$, and decide whether a statistical–computational gap occurs at
$q = 2$, $d = 3$ (or $d \ge 4$), for example via cavity or free-energy bounds.

## What is known

- **Exact recovery, logarithmic degree:** in the regime of degree $\Theta(\log n)$ the exact-recovery
  threshold is known, characterized through a generalized Chernoff–Hellinger divergence and
  achieved by semidefinite programming (Chien, Lin and Wang 2018; Kim, Bandeira and Goemans 2018).
- **Kesten–Stigum prediction:** Angelini, Caltagirone, Krzakala and Zdeborová (2015) conjectured
  the belief-propagation / Kesten–Stigum threshold for sparse weak recovery; in the source's
  description it takes the form $(d-1)\lambda^2 \bar d > 1$ for an effective eigenvalue $\lambda$
  and average degree $\bar d$.
- **Spectral recovery above KS:** non-backtracking spectral methods achieve weak recovery above
  this threshold (Pal and Zhu 2021; Stephan and Zhu 2022).
- **Graph case:** for $d = 2$, $q = 2$ the Kesten–Stigum and information-theoretic thresholds
  coincide (Mossel, Neeman and Sly 2015).
- **Pitfalls:** do not conflate exact recovery at degree $\Theta(\log n)$ (solved) with weak
  recovery at constant degree (open). In 3-uniform hypergraphs, non-symmetric 2-vs-1 edge weights can
  change whether a
  computational–statistical gap exists (source).

## References

- M. C. Angelini, F. Caltagirone, F. Krzakala, and L. Zdeborová, "Spectral detection on sparse
  hypergraphs," Allerton, 2015.
- C. Kim, A. S. Bandeira, and M. X. Goemans, "Stochastic block model for hypergraphs: Statistical
  limits and a semidefinite programming approach," arXiv, 2018.
- S. Pal and Y. Zhu, "Community detection in the sparse hypergraph stochastic block model,"
  Random Structures Algorithms, 2021.
- L. Stephan and Y. Zhu, "Sparse random hypergraphs: Non-backtracking spectra and community
  detection," FOCS, 2022.
