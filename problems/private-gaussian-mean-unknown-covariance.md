---
id: private-gaussian-mean-unknown-covariance
title: Efficient Differentially Private Gaussian Mean Estimation with Unknown Covariance
summary: Estimating the mean of a high-dimensional Gaussian under differential privacy is understood when the covariance is known. With unknown covariance, an exponential-time method needs only about as many samples, but known fast methods need more. Can a polynomial-time private estimator match the optimal sample complexity?
status: attempted
category: security-privacy
posed_by: Gavin Brown, Marco Gaboardi, Adam Smith, Jonathan Ullman and Lydia Zakynthinou
posed_year: 2021
tags: [differential-privacy, mean-estimation, gaussian, sample-complexity, computational-statistical-gap, covariance-estimation]
lean_status: pending
---

## Statement

A randomized algorithm $\mathcal{A}$ mapping datasets $(x_1, \dots, x_n) \in (\mathbb{R}^d)^n$ to
outputs is **$(\varepsilon, \delta)$-differentially private** if for all datasets $D, D'$
differing in one entry and all measurable sets $S$,
$\Pr[\mathcal{A}(D) \in S] \le e^{\varepsilon} \Pr[\mathcal{A}(D') \in S] + \delta$.

Given $n$ i.i.d. samples from $\mathcal{N}(\mu, \Sigma)$ with unknown $\mu \in \mathbb{R}^d$ and
unknown $\Sigma \succ 0$ (no a priori bounds on $\|\mu\|$ or on the condition number of
$\Sigma$), the task is to output $\hat{\mu}$ with Mahalanobis error
$\|\Sigma^{-1/2}(\hat{\mu} - \mu)\|_2 \le \alpha$ with probability at least $2/3$, for every
$(\mu, \Sigma)$.

**Problem.** Is there an $(\varepsilon, \delta)$-differentially private algorithm for this task
that runs in time polynomial in $n$ and $d$ and uses
$$
n = \Big(\frac{d}{\alpha^2} + \frac{d}{\alpha \varepsilon} + \frac{\log(1/\delta)}{\varepsilon}\Big)
\cdot \mathrm{polylog}\big(d, 1/\alpha, 1/\varepsilon, \log(1/\delta)\big)
$$
samples, matching the best exponential-time sample complexity? An answer is such an algorithm,
or evidence of a computational barrier: a lower bound in a restricted model of computation, or
a reduction from a problem believed hard.

## Background

For known covariance, private Gaussian mean estimation is understood up to logarithmic factors.
For unknown covariance, the natural approach is to estimate $\Sigma$ privately first, which costs
about $d^2$ samples. Brown, Gaboardi, Smith, Ullman and Zakynthinou (2021) showed that this
detour is statistically unnecessary: an exponential-time private estimator achieves the
known-covariance sample complexity with no $d^2$ penalty. Whether efficient algorithms can do
the same is a computational-versus-statistical question within privacy. The catalog entry
`ldp-minimax-kl-sharp` concerns local differential privacy; this entry concerns the central
model.

**Related questions.** (i) Close the logarithmic factors in $\log(1/\delta)$ for private Gaussian
covariance estimation in the Frobenius-type error
$\|\Sigma^{-1/2} \hat{\Sigma} \Sigma^{-1/2} - I_d\|_F \le \alpha$ (equivalently, total-variation
error $\alpha$). (ii) Determine the exact optimal sample complexity $n^*(d, \alpha, \varepsilon, \delta)$,
including polylogarithmic factors, for both tasks.

## What is known

- **Known covariance ($\Sigma = I_d$):** Karwa and Vadhan (2018) and Kamath, Li, Singhal and
  Ullman (2019) established the tight sample complexity
  $n = \tilde{\Theta}\big(\frac{d}{\alpha^2} + \frac{d}{\alpha \varepsilon} + \frac{\log(1/\delta)}{\varepsilon}\big)$.
- **Unknown covariance, exponential time:** Brown, Gaboardi, Smith, Ullman and Zakynthinou (2021)
  and Ashtiani and Liaw (2022) proved that private mean estimation achieves
  $n = \tilde{O}\big(d/\alpha^2 + d/(\alpha\varepsilon) + \log(1/\delta)/\varepsilon\big)$, with no
  $d^2$ penalty.
- **Covariance estimation:** $n = \tilde{\Theta}\big(d^2/\alpha^2 + d^2/(\alpha\varepsilon) + \log(1/\delta)/\varepsilon\big)$
  (Kamath et al. 2022).
- **Unknown covariance, polynomial time:** the algorithms of Brown, Hopkins and Smith (2023) and
  Duchi, Haque and Kuditipudi (2023) either require $n = \tilde{\Omega}(d^{3/2}/\varepsilon)$ or
  lose factors in $\alpha$, $\varepsilon$ or $\log(1/\delta)$.
- **Pitfalls.** Pure $\varepsilon$-DP ($\delta = 0$) requires bounded parameters, for example
  $\|\mu\|_2 \le R$ and $\kappa^{-1} I \preceq \Sigma \preceq \kappa I$, whereas approximate
  $(\varepsilon, \delta)$-DP with $\delta > 0$ removes the dependence on $R$ and $\kappa$.

## References

- G. Kamath, J. Li, V. Singhal, and J. Ullman, "Privately learning high-dimensional
  distributions," COLT, 2019.
- G. Brown, M. Gaboardi, A. Smith, J. Ullman, and L. Zakynthinou, "Covariance-aware private
  mean estimation without private covariance estimation," NeurIPS, 2021.
- G. Kamath, A. Mouzakis, V. Singhal, T. Steinke, and J. Ullman, "A private and
  computationally-efficient estimator for unbounded Gaussians," COLT, 2022.
- G. Brown, S. B. Hopkins, and A. Smith, "Fast, sample-efficient, affine-invariant private mean
  and covariance estimation for subgaussian distributions," COLT, 2023.
