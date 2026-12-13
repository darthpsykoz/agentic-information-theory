---
id: sparse-pca-computational-gap
title: Computational–Statistical Gap in Sparse PCA Without the Planted Clique Hypothesis
summary: A sparse direction hidden in noisy high-dimensional data can be detected from far fewer samples than any known fast algorithm needs. The gap is proved only assuming planted clique is hard. Is it real unconditionally, or under weaker assumptions, and what are the exact thresholds?
status: attempted
category: statistical-info-theory
posed_by: Quentin Berthet and Philippe Rigollet
posed_year: 2013
tags: [statistical-info-theory, information-computation-gap, sparse-pca, spiked-covariance, hypothesis-testing, average-case-complexity]
lean_status: pending
---

## Statement

For integers $n, p, k$ with $1 \le k \le p$ and a signal strength $\lambda > 0$, let $v \in \mathbb{R}^p$
be drawn by choosing a uniformly random $k$-subset $S \subseteq \{1, \dots, p\}$ and setting
$v_i \in \{\pm 1/\sqrt{k}\}$ (independent uniform signs) for $i \in S$ and $v_i = 0$ otherwise.
Observe $n$ samples $X_1, \dots, X_n \in \mathbb{R}^p$ under one of
$$H_0: X_i \text{ i.i.d. } \mathcal{N}(0, I_p), \qquad H_1: X_i \text{ i.i.d. } \mathcal{N}(0, I_p + \lambda v v^\top) \text{ given } v.$$
Let $p, k, \lambda$ be functions of $n$. A test *succeeds* if
$\Pr_{H_0}[\text{output } 1] + \Pr_{H_1}[\text{output } 0] \to 0$ as $n \to \infty$.

The information-theoretic threshold is $\lambda_{\mathrm{IT}} \asymp \sqrt{k \log(p/k)/n}$, and the
best polynomial-time threshold is $\lambda_{\mathrm{poly}} \asymp \min\{k/\sqrt{n}, \sqrt{p/n}\}$.
They differ when $k \ll \sqrt{p}$.

**Sparse PCA hardness conjecture (prove or disprove).** Take $p = n$, $k = \lfloor n^{\alpha} \rfloor$
and $\lambda = n^{-\gamma}$ with $0 < \alpha < 1/2$ and $1/2 - \alpha < \gamma < (1 - \alpha)/2$, so that
$\lambda_{\mathrm{IT}} \ll \lambda \ll \lambda_{\mathrm{poly}}$. Then a (computationally
unbounded) test succeeds, but no polynomial-time test succeeds.

Hardness is already known *assuming* the Planted Clique Hypothesis (see the catalog entry
`planted-clique-threshold`). An answer must either give a polynomial-time test that succeeds in
this regime, or prove the hardness without that hypothesis: unconditionally, or from a standard
worst-case assumption.

## Background

Sparse PCA is a central example of an information–computation gap in high-dimensional
statistics. With exhaustive search over supports the spike is detectable just above
$\lambda_{\mathrm{IT}}$, but diagonal thresholding, semidefinite relaxations and every other
known efficient method need $\lambda \gtrsim \lambda_{\mathrm{poly}}$. Berthet and Rigollet (2013)
first explained the gap by an average-case reduction from planted clique. Later reductions
covered the full phase diagram, but all evidence of hardness rests on planted clique or on
restricted models of computation such as low-degree polynomials.

**Related questions.**
- Exact constants for exact support recovery, including with missing data or adversarial
  (Huber) contamination.
- The tight tradeoff for multi-spike sparse PCA ($r \ge 2$ spikes).

## What is known

- **Information-theoretic rates.** Sharp minimax rates $\Theta(\sqrt{k \log(p/k)/n})$
  (Amini–Wainwright 2009; Cai–Ma–Wu 2013).
- **Efficient algorithms.** Diagonal thresholding needs $n = \Omega(k^2 \log p / \lambda^2)$
  (Amini–Wainwright 2009). SDP relaxations also fail once $k \gtrsim \sqrt{n}$
  (Krauthgamer–Nadler–Vilenchik 2015).
- **Conditional hardness.** Berthet and Rigollet (2013) gave the first reduction from planted
  clique, for sub-Gaussian or restricted models. Gao–Ma–Zhou (2017) and Brennan–Bresler (2020)
  gave sharp reductions for the Gaussian model across the full $(\lambda, k, p, n)$ phase
  diagram.
- **Low-degree evidence.** Ding–Kunisky–Wein–Bandeira proved matching low-degree polynomial
  lower bounds.
- **Pitfall.** When $\lambda \gg \sqrt{p/n}$ (the BBP spectral threshold), ordinary PCA succeeds
  and there is no gap. The gap occurs only for $\lambda \ll \sqrt{p/n}$: with $k \ll \sqrt{p}$
  when $p \asymp n$, and with $k \gtrsim \sqrt{n}$ when $\lambda = \Theta(1)$.

## References

- A. A. Amini and M. J. Wainwright, "High-dimensional analysis of semidefinite relaxations for
  sparse principal components," Ann. Statist., 2009.
- Q. Berthet and P. Rigollet, "Complexity theoretic lower bounds for sparse principal component
  detection," Proc. COLT, 2013.
- T. T. Cai, Z. Ma, and Y. Wu, "Sparse PCA: Optimal rates and adaptive estimation," Ann.
  Statist., 2013.
- M. Brennan and G. Bresler, "Reducibility and statistical-computational gaps from secret
  leakage," Proc. COLT, 2020.
