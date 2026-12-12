---
id: renyi-epi-fixed-dimension
title: Sharp Fixed-Dimension Constant in the Rényi Entropy Power Inequality
summary: The Rényi entropy power inequality says that adding independent random vectors increases Rényi entropy power, up to a constant. The best constant valid in every dimension is known, but in any fixed dimension, even on the real line, the optimal constant and its extremal distributions are unknown.
status: attempted
category: entropy-inequalities
posed_by: Sergey G. Bobkov and Gennadiy P. Chistyakov; Mokshay Madiman, James Melbourne and Peng Xu
posed_year: 2015
tags: [entropy-inequalities, renyi-entropy, entropy-power-inequality, young-inequality, extremizers]
lean_status: pending
---

## Statement

For a random vector $X \in \mathbb R^d$ with density $f$ and an order $\alpha \in (0, \infty) \setminus \{1\}$,
let
$$
h_\alpha(X) = \frac{1}{1 - \alpha} \ln \int_{\mathbb R^d} f(x)^\alpha \, dx, \qquad
N_\alpha(X) = \exp\!\Big(\frac{2}{d}\, h_\alpha(X)\Big)
$$
be the Rényi differential entropy and Rényi entropy power. For $\alpha > 1$ and $d \ge 1$ define the
**fixed-dimension sharp constant**
$$
c^*(\alpha, d) = \inf\left\{ \frac{N_\alpha(X + Y)}{N_\alpha(X) + N_\alpha(Y)} \;:\; X, Y \text{ independent on } \mathbb R^d,\ 0 < N_\alpha(X), N_\alpha(Y) < \infty \right\}.
$$

**Problem.** Determine $c^*(\alpha, d)$ exactly for some $\alpha \in (1, \infty)$ and some fixed $d$; the
flagship case is $d = 1$, $\alpha = 2$. An answer is a closed form for the infimum together with a proof,
and a description of the extremizing (or extremizing-sequence) laws.

Elementary bounds: $c_*(\alpha) \le c^*(\alpha, d) \le 1$, where
$c_*(\alpha) = \inf_d c^*(\alpha, d)$ is the dimension-free constant
(see `renyi-entropy-power-sharp`; $c_*(2) = 27/32$), and the upper bound $1$ comes from independent
Gaussians, for which $N_\alpha$ is proportional to the variance. For $\alpha > 3$, i.i.d. uniforms on an
interval give $c^*(\alpha, 1) \le \tfrac12\big((\alpha+1)/2\big)^{2/(\alpha-1)} < 1$.

## Background

Shannon's entropy power inequality ($\alpha = 1$) holds with constant $1$ and exponent $1$, with equality
exactly for Gaussians with proportional covariances. For $\alpha \neq 1$ Gaussians are no longer
extremal, and the inequality $N_\alpha(X + Y)^\lambda \ge c(\alpha, d)\big(N_\alpha(X)^\lambda + N_\alpha(Y)^\lambda\big)$
needs either a constant $c < 1$ or an exponent $\lambda > 1$. Rényi EPIs control convolutions in
$L^p$ (they are equivalent to sharp Young inequalities with entropy constraints) and appear in
convex geometry and in bounds on sums of independent random variables.

The catalog entry `renyi-entropy-power-sharp` settles the best **dimension-free** constant for
$\alpha > 1$ (Ram–Sason 2016 plus a uniform-ball limit as $d \to \infty$) and records the fixed-dimension
question as open. This entry asks for that fixed-dimension constant.

**Related questions.**
- The exact attainable region of $(N_\alpha(X), N_\alpha(Y), N_\alpha(X+Y))$, for $\alpha > 1$ and for
  $\alpha \in (0, 1)$.
- The sharpest exponent $\lambda(\alpha)$ for which $c = 1$ holds.
- Tight Rényi EPI constants for $\alpha \in (0, 1)$ under log-concavity or other structural assumptions.

## What is known

- **Shannon case.** For $\alpha = 1$, $c = 1$ and $\lambda = 1$ are tight, with equality iff the summands
  are Gaussians with proportional covariances (source entry).
- **Constants for $\alpha > 1$.** Bobkov and Chistyakov (2015) proved
  $N_\alpha(X + Y) \ge c_\alpha (N_\alpha(X) + N_\alpha(Y))$ with $c_\alpha = e^{-1}\alpha^{1/(\alpha-1)}$, tending to
  $e^{-1}$ as $\alpha \to \infty$. This was sharpened by Ram and Sason (2016) and Madiman, Melbourne and Xu
  (2017). Ram–Sason's two-summand constant is the sharp dimension-free constant $c_*(\alpha)$ (catalog
  entry `renyi-entropy-power-sharp`).
- **$\alpha = \infty$.** With two summands, $N_\infty(X + Y) \ge \tfrac12 (N_\infty(X) + N_\infty(Y))$ holds with
  sharp constant $1/2$ in every dimension $d$. For $n \ge 3$ summands, $1/2$ fails for $d \ge 3$, and the
  summand-independent sharp constant decays toward $e^{-1}$ as $d \to \infty$ (source entry; see
  Madiman–Melbourne–Xu 2017).
- **Exponent relaxation.** For $\alpha > 1$, $c = 1$ holds with exponent $\lambda = \frac{\alpha + 1}{2}$
  (Bobkov–Marsiglietti 2017), sharpened by Li (2018).
- **$\alpha \in (0, 1)$.** Universal Bobkov–Chistyakov-type constants fail without structural assumptions
  (Li–Marsiglietti–Melbourne); bounds under log-concavity are due to Marsiglietti–Kostina (2018) and
  Marsiglietti–Melbourne.
- **Conjectured extremizers.** The source states, as open, the Wang–Madiman conjecture that generalized
  Gaussian / Barenblatt distributions extremize the $\alpha$-Rényi EPI for $\alpha > \frac{d}{d+2}$, proved
  only at $\alpha = 1$ and $\alpha = \infty$. **Caution:** the catalog entry `renyi-entropy-power-sharp`
  records that Jaye, Livshyts, Paouris and Pivovarov (2020, Prop. 4.1) refute this conjecture for $d = 1$,
  $\alpha = 2$ with i.i.d. summands, and for products of one-dimensional generalized Gaussians in every $d$
  (Remark 4.2). Any proposed extremizer must avoid these counterexamples.
- **Pitfalls.** Gaussians are not extremizers for $\alpha \ne 1$. Do not assume $\lambda = 1$, $c = 1$ for
  all $\alpha > 1$: for i.i.d. one-dimensional uniforms,
  $N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y)) = \tfrac12\big((\alpha+1)/2\big)^{2/(\alpha-1)}$, which equals $9/8 > 1$
  at $\alpha = 2$, drops below $1$ for $\alpha > 3$, and tends to $1/2$ as $\alpha \to \infty$.

## References

- S. G. Bobkov and G. P. Chistyakov, "Entropy power inequality for the Rényi entropy," IEEE Trans. Inf. Theory, 2015.
- E. Ram and I. Sason, "On Rényi entropy power inequalities," IEEE Trans. Inf. Theory, 2016.
- M. Madiman, J. Melbourne, and P. Xu, "Forward and reverse entropy power inequalities in convex geometry," in *Convexity and Concentration* (IMA Vol. 161), 2017.
- S. G. Bobkov and A. Marsiglietti, "Variants of the entropy power inequality," IEEE Trans. Inf. Theory, 2017.
- J. Li, "Rényi entropy power inequality and a quasi-linear mean inequality," IEEE Trans. Inf. Theory, 2018.
- B. Jaye, G. V. Livshyts, G. Paouris, and P. Pivovarov, "Remarks on the Rényi entropy of a sum of IID random variables," IEEE Trans. Inf. Theory, 2020 (arXiv:1904.08038).
