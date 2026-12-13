---
id: sparse-regression-computational-gap
title: Computational Threshold of Binary Sparse Linear Regression at Polynomially Small Noise
summary: A sparse binary signal is observed through a few noisy random linear measurements. Information theory says how few measurements suffice, but known efficient algorithms need many more, except at extremely low noise where lattice reduction succeeds. Where exactly does the efficient threshold lie in between?
status: attempted
category: statistical-info-theory
posed_by: David Gamarnik and Ilias Zadik
posed_year: 2019
tags: [sparse-regression, statistical-computational-gap, all-or-nothing, overlap-gap-property, submatrix-localization]
lean_status: pending
---

## Statement

**Model (binary sparse linear regression).** Observe $y = X\beta + z \in \mathbb{R}^n$, where
$X \in \mathbb{R}^{n \times p}$ has i.i.d. $\mathcal N(0, 1)$ entries, $z \sim \mathcal N(0, \sigma^2 I_n)$,
and $\beta \in \{0, 1\}^p$ is uniformly random among vectors with exactly $k$ ones, $k = o(p)$.
The information-theoretic sample size is
$$n_{\mathrm{IT}} = \frac{2k \log(p/k)}{\log(1 + k/\sigma^2)},$$
at which recovery undergoes an all-or-nothing transition (Reeves, Xu and Zadik 2019), while
LASSO, AMP and local methods need about $n_{\mathrm{LASSO}} \approx 2k \log p$ samples.

**Problem.** For polynomially small noise $\sigma = p^{-\alpha}$ with fixed $\alpha > 0$,
determine the computational threshold: the smallest sample size $n_{\mathrm{alg}}(k, p, \alpha)$,
up to $1 + o(1)$ factors, at which some polynomial-time algorithm recovers $\beta$ with probability
$1 - o(1)$. In particular, decide whether polynomial-time recovery is possible with
$n \le (1 - \varepsilon)\, n_{\mathrm{LASSO}}$ for some fixed $\varepsilon > 0$, or prove a lower
bound against a model of computation broader than low-degree polynomials.

## Background

Sparse linear regression is a flagship planted-structure model with a sharp phase diagram.
Reeves, Xu and Zadik (2019) proved an exact all-or-nothing information-theoretic transition at
$n_{\mathrm{IT}}$, while an Overlap Gap Property obstructs local methods, LASSO and AMP below about
$2k \log p$ samples (Gamarnik and Zadik 2022). At exponentially small noise, lattice basis
reduction (LLL) breaks this barrier entirely and recovers $\beta$ from as few as $n = 1$ sample,
which shows that low-degree lower bounds can fail for discrete signals at vanishing noise.
Between the exponentially small noise regime, where LLL works, and constant noise lies the
regime of polynomially small noise, where LLL fails and AMP and LASSO remain far above
$n_{\mathrm{IT}}$.

The source pairs this with a second model, discussed under related questions. Neighbouring
catalog entries on statistical–computational gaps are `planted-clique-threshold`,
`sparse-pca-computational-gap` and `spiked-tensor-pca-threshold`.

**Related questions (from the source).**
- *Gaussian submatrix localization (biclustering).* Observe
  $Y = \lambda \mathbf 1_S \mathbf 1_T^\top + Z \in \mathbb{R}^{n \times n}$, $|S| = |T| = k$,
  $Z_{ij}$ i.i.d. $\mathcal N(0, 1)$. Determine the exact polynomial-time recovery boundary for
  linear ($k = \beta n$) and sublinear ($k = n^\alpha$) sizes, in particular the exact constants in
  the linear regime.
- Unconditional lower bounds for sparse regression beyond the low-degree polynomial framework.

## What is known

- **All-or-nothing IT transition:** exact recovery threshold $n_{\mathrm{IT}}$ as above, with an
  all-or-nothing phenomenon (Reeves, Xu and Zadik 2019).
- **Overlap Gap Property:** obstructs local methods, LASSO and AMP below
  $n_{\mathrm{LASSO}} \approx 2k \log p$ (Gamarnik and Zadik 2022).
- **Lattice methods at vanishing noise:** in the very-low-noise regime (exponentially small
  $\sigma$, e.g. $\sigma \ll 2^{-p}$) lattice basis reduction recovers $\beta$ down to $n = 1$,
  breaking the LASSO/AMP/low-degree barrier (Gamarnik, Kızıldağ and Zadik 2021). Lattice methods
  likewise surpass sum-of-squares in a clustering problem (Zadik, Song, Wein and Bruna 2022).
- **Submatrix localization:** the information-theoretic threshold is
  $\lambda \asymp \sqrt{\log(n/k)/k}$, while spectral/SDP methods need $\lambda \asymp \sqrt n / k$
  for $k = o(\sqrt n)$ (Ma and Wu 2015; Hajek, Wu and Xu 2017); this gap is linked to planted
  clique by Brennan, Bresler and Huleihel (2018).
- **Pitfalls:** low-degree polynomial lower bounds can fail when signal entries are discrete
  ($\beta \in \{0,1\}^p$) and noise is exponentially small, so always specify the noise scaling
  $\sigma(p)$ carefully (source).

## References

- Z. Ma and Y. Wu, "Computational barriers in minimax submatrix detection," Ann. Statist., 2015.
- B. Hajek, Y. Wu, and J. Xu, "Information limits for recovering a hidden community," IEEE Trans.
  Inf. Theory, 2017.
- G. Reeves, J. Xu, and I. Zadik, "The all-or-nothing phenomenon in sparse linear regression,"
  COLT, 2019.
- D. Gamarnik, E. C. Kızıldağ, and I. Zadik, "Inference in high-dimensional linear regression via
  lattice basis reduction and integer relation detection," IEEE Trans. Inf. Theory, 2021.
- I. Zadik, M. J. Song, A. S. Wein, and J. Bruna, "Lattice-based methods surpass sum-of-squares in
  clustering," COLT, 2022.
