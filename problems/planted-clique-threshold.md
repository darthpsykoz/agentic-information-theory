---
id: planted-clique-threshold
title: Computational Threshold of the Planted Clique Problem
summary: A random graph may hide a planted clique of k vertices. Statistically it can be detected once k exceeds about 2 log n, yet every known fast algorithm needs k near the square root of n. Can efficient algorithms beat the square root, or is there a provable barrier?
status: attempted
category: statistical-info-theory
posed_by: Mark Jerrum
posed_year: 1992
tags: [statistical-info-theory, information-computation-gap, planted-clique, hypothesis-testing, average-case-complexity]
lean_status: pending
---

## Statement

For $n \ge 1$ and $1 \le k \le n$, let $H_0$ be the Erdős–Rényi graph $G(n, 1/2)$ and let $H_1$ be
$G(n, 1/2)$ with a clique planted on a uniformly random set of $k$ vertices (all $\binom k2$ edges
among them added). A test is a (possibly randomized) algorithm that reads the adjacency matrix and
outputs $0$ or $1$; it *succeeds at $k = k(n)$* if
$$
\Pr_{H_0}[\text{output } 1] + \Pr_{H_1}[\text{output } 0] \to 0 \qquad (n \to \infty).
$$

**Planted Clique Hypothesis (prove or disprove).** For every fixed $\varepsilon \in (0, 1/2)$, no
polynomial-time test succeeds at $k = \lfloor n^{1/2 - \varepsilon} \rfloor$.

A polynomial-time test succeeding at $k = n^{1/2-\varepsilon}$ for some $\varepsilon > 0$ disproves
the hypothesis. A proof of the hypothesis, unconditional or from a standard worst-case assumption
such as $\mathrm{P} \ne \mathrm{NP}$ or ETH, proves it. (An unconditional proof would in particular
separate $\mathrm{P}$ from $\mathrm{NP}$: checking for a clique of size $k$ is an NP question
that succeeds once $k \ge (2+\delta)\log_2 n$.) The same question for *recovery* of the planted
set is equivalent here for $k = \omega(\log n)$.

## Background

Planted clique is the canonical information–computation gap. Detection and recovery are possible
information-theoretically as soon as $k$ exceeds the clique number $(2+o(1))\log_2 n$ of
$G(n,1/2)$, by exhaustive search, but every known polynomial-time method needs
$k = \Omega(\sqrt n)$. The Planted Clique Hypothesis anchors average-case reductions that
transfer the $\sqrt n$ barrier to sparse PCA, submatrix detection, hypergraph planted clique and
many other high-dimensional inference problems (Brennan–Bresler 2020), so resolving it would
calibrate a large family of statistical–computational thresholds.

**Related questions.** Spiked tensor PCA (catalog entry `spiked-tensor-pca-threshold`) and hypergraphic planted clique are the higher-order analogues; the reductions above
also ask whether $\sqrt n$ hardness can be derived from weaker average-case assumptions.

## What is known

- **Information-theoretic threshold.** Detection and recovery occur sharply at
  $k = (2 + o(1))\log_2 n$, the clique number of $G(n, 1/2)$ (source entry).
- **Algorithms at $\sqrt n$.** Spectral methods and approximate message passing succeed at
  $k = \Omega(\sqrt n)$ (Alon–Krivelevich–Sudakov 1998; Deshpande–Montanari 2015).
- **Restricted lower bounds.** Metropolis chains fail (Jerrum 1992); Statistical Query algorithms
  fail (Feldman et al. 2017); low-degree polynomials of degree $O(\log n)$ fail (Hopkins 2018);
  Sum-of-Squares of degree $d$ fails up to $k \ll n^{1/2 - O(d/\log n)}$ (Barak et al. 2019).
- **Reductions.** The hypothesis implies statistical–computational gaps across sparse PCA,
  submatrix detection and hypergraphic planted clique (Brennan–Bresler 2020).
- **Pitfalls.** Low-degree and SoS lower bounds do not rule out lattice-reduction (LLL) or
  algebraic algorithms in general, though no LLL attack is known for standard unweighted planted
  clique. Distinguish *detection* (hypothesis testing) from *recovery*; they are equivalent here
  for $k = \omega(\log n)$.

## References

- M. Jerrum, "Large cliques elude the Metropolis process," Random Structures Algorithms, 1992.
- N. Alon, M. Krivelevich, and B. Sudakov, "Finding a large hidden clique in a random graph," Random Structures Algorithms, 1998.
- B. Barak et al., "A nearly tight sum-of-squares lower bound for the planted clique problem," SIAM J. Comput., 2019.
- M. Brennan and G. Bresler, "Reducibility and statistical-computational gaps from secret leakage," COLT, 2020.
