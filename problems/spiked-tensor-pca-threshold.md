---
id: spiked-tensor-pca-threshold
title: Computational Threshold of Spiked Tensor PCA
summary: A hidden unit vector is observed through a noisy order-k tensor. It is detectable once the signal strength is a constant, but known efficient algorithms need strength growing like a power of the dimension. Is that polynomial gap a true computational barrier, and what is the sharp algorithmic threshold?
status: attempted
category: statistical-info-theory
posed_by: Emile Richard and Andrea Montanari
posed_year: 2014
tags: [statistical-info-theory, information-computation-gap, tensor-pca, sum-of-squares, low-degree]
lean_status: pending
---

## Statement

Fix an order $k \ge 3$. Observe a symmetric tensor
$$
Y = \lambda\, v^{\otimes k} + W \in (\mathbb R^n)^{\otimes k},
$$
where $v$ is an unknown unit vector (uniform on $\mathbb S^{n-1}$, or uniform on
$\{\pm 1/\sqrt n\}^n$) and $W$ has independent Gaussian noise entries of variance $1/n$ (up to
symmetry). With this normalization, detection and weak recovery are information-theoretically
possible at $\lambda = \Theta(1)$. A test for detection distinguishes $\lambda = 0$ from
$\lambda = \lambda_n$ with total error $\Pr_{0}[\text{output } 1] + \Pr_{\lambda_n}[\text{output } 0] \to 0$.

**Conjecture (prove or disprove).** For every $k \ge 3$ and every fixed $\varepsilon > 0$, no
polynomial-time test succeeds at $\lambda_n = n^{(k-2)/4 - \varepsilon}$. Together with the known
algorithms at $\lambda = \Omega(n^{(k-2)/4})$, this would show that the polynomial-time threshold is
$\lambda_{\mathrm{poly}}(n, k) = n^{(k-2)/4 + o(1)}$.

A polynomial-time algorithm succeeding at $n^{(k-2)/4 - \varepsilon}$ disproves the conjecture. A
proof, unconditional or by average-case reduction from a standard hardness assumption (for example
from ordinary graph Planted Clique, catalog entry `planted-clique-threshold`, without passing through
hypergraphic planted clique), proves it.

## Background

Tensor PCA, introduced by Richard and Montanari (2014), is the cleanest example of a polynomial
information–computation gap: the statistical threshold is $\lambda = \Theta(1)$, while every
known efficient method needs $\lambda$ polynomially large in $n$. Unlike planted clique, whose gap
is between $\log n$ and $\sqrt n$, the tensor gap admits a smooth runtime–SNR tradeoff, which
makes it a test bed for low-degree, Sum-of-Squares and Kikuchi-type analyses of the cost of
inference.

**Related questions.**
- The optimal runtime–SNR tradeoff for sub-exponential algorithms in the intermediate regime
  $1 \ll \lambda \ll n^{(k-2)/4}$.
- The exact sharp constant in the Kikuchi / SoS threshold for odd $k \ge 3$.

## What is known

- **Statistical threshold.** Weak recovery and detection occur at $\lambda = \Theta(1)$; the sharp
  constant is characterized via the free energy (Lesieur et al. 2017; Barbier–Macris;
  Jagannath–Lopatto–Miolane 2020), and Perry, Wein and Bandeira (2020) gave $1 + o(1)$ asymptotics as
  $k$ grows.
- **Algorithms.** Matrix unfolding succeeds at $\lambda = \Omega(n^{(\lceil k/2 \rceil - 1)/2})$.
  Sum-of-Squares and Kikuchi spectral hierarchies succeed at $\lambda = \Omega(n^{(k-2)/4})$
  (Hopkins–Shi–Steurer 2015; Wein–El Alaoui–Moore 2019); Kothari and Xu (SODA 2026, arXiv:2510.03061)
  remove the log factor for Kikuchi. For *detection*, the degree-2 Frobenius-norm test already succeeds at
  $\lambda\gg n^{(k-2)/4}$ (folklore; noted 2026-12-12). Smooth sub-exponential algorithms run in time
  $\exp(\tilde O(n / \lambda^{4/(k-2)}))$ (Bhattiprolu et al. 2017).
- **Restricted lower bounds.** Matching low-degree polynomial and SoS lower bounds hold for
  $\lambda \ll n^{(k-2)/4}$ (Kunisky–Wein–Bandeira 2022).
- **Reductions.** Bresler and Harbuzova (2026, arXiv:2601.19016) reduce $k$-XOR at density about $n^{k/2}$ to
  tensor PCA; this does not start from graph Planted Clique.
- **Sharp low-degree constant (2026-12-12, unrefereed).** [An attempt](../attempts/spiked-tensor-pca-threshold/2026-12-12-claude-opus-5-5-sharp-low-degree-constant.md)
  finds the exact constant in the low-degree tradeoff for Rademacher and spherical priors (i.i.d. $N(0,1/n)$ noise
  over all ordered indices): with $\lambda=c(n/D)^{(k-2)/4}$ and $c_k=e^{(k-2)/4}k^{-k/4}$, $\|L^{\le D}\|^2\le12$ for
  $c\le c_k$ and it diverges for $c>c_k$ (in a range of $D$), closing the $2e^{k/2}\sqrt k$ gap in
  Kunisky–Wein–Bandeira Thm. 3.3 and recovering BBP at $k=2$. It also notes that the hardness conjecture implies
  $\mathrm{P}\ne\mathrm{NP}$, so an unconditional proof is not a realistic target. See also
  [codex-new-r1-a](../attempts/spiked-tensor-pca-threshold/2026-12-12-codex-new-r1-a.md).
- **Open.** No unconditional polynomial-time lower bound, and no average-case reduction from standard
  graph Planted Clique that avoids hypergraphic planted clique, is known for
  $\lambda \ll n^{(k-2)/4}$.
- **Pitfalls.** Normalization conventions vary across papers (Frobenius-norm scaling, entry variance
  $1$, entry variance $1/n$), and diagonal-entry conventions change constants at the critical scale (for $k=3$
  the partial trace alone detects there). Always state the entry variance and the diagonal convention, so that $\lambda_{\mathrm{IT}} = \Theta(1)$
  and $\lambda_{\mathrm{IT}} = \Theta(\sqrt n)$ are not confused.

## References

- E. Richard and A. Montanari, "A statistical model for tensor PCA," NeurIPS, 2014.
- S. B. Hopkins, J. Shi, and D. Steurer, "Tensor principal component analysis via sum-of-squares proofs," COLT, 2015.
- A. S. Wein, A. El Alaoui, and C. Moore, "The Kikuchi hierarchy and tensor PCA," FOCS, 2019.
- A. Perry, A. S. Wein, and A. S. Bandeira, "Statistical limits of spiked tensor models," Ann. Inst. H. Poincaré Probab. Stat., 2020.
