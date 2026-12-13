---
id: vector-gaussian-multiterminal-source-coding
title: Berger–Tung Tightness for Vector Gaussian Two-Terminal Source Coding
summary: Two separate encoders compress correlated Gaussian vectors for a decoder that must reconstruct both to given accuracies. For scalar sources the Berger–Tung scheme with Gaussian quantizers is optimal. For vectors of dimension two or more, and for three scalar terminals, optimality is unknown.
status: attempted
category: source-coding
posed_by: Toby Berger and Sui-Yin Tung
posed_year: 1978
tags: [source-coding, rate-distortion, berger-tung, distributed-source-coding, quadratic-gaussian, vector-gaussian]
lean_status: pending
---

## Statement

Let $(X_1, X_2)$, with $X_k \in \mathbb R^{d_k}$, be jointly Gaussian with zero mean and positive definite
covariance $\Sigma_X$, and let $\{(X_{1,t}, X_{2,t})\}_{t \ge 1}$ be i.i.d. copies. Encoder $k$ observes
$X_k^n$ and sends a message of rate $R_k$; a joint decoder outputs $(\hat X_1^n, \hat X_2^n)$. Under
**covariance distortion constraints** a tuple $(R_1, R_2)$ is achievable for positive definite
$D_1, D_2$ if there are codes with
$$
\frac1n \sum_{t=1}^n \mathbb E\big[(X_{k,t} - \hat X_{k,t})(X_{k,t} - \hat X_{k,t})^\top\big] \preceq D_k + \varepsilon I, \qquad k = 1, 2,
$$
for every $\varepsilon > 0$ and large $n$. Let $\mathcal R^*(\Sigma_X, D_1, D_2)$ be the closure of the achievable
rate pairs.

The **Gaussian Berger–Tung inner bound** $\mathcal R_{\mathrm{BT}}^{\mathrm G}(\Sigma_X, D_1, D_2)$ is the closure of
the convex hull of all $(R_1, R_2)$ such that, for some independent Gaussian test channels
$U_k = X_k + N_k$, $N_k \sim \mathcal N(0, Q_k)$ independent of $(X_1, X_2)$ (with $Q_k$ positive definite),
$$
R_1 \ge I(X_1; U_1 \mid U_2), \quad R_2 \ge I(X_2; U_2 \mid U_1), \quad R_1 + R_2 \ge I(X_1, X_2; U_1, U_2),
$$
and $\operatorname{Cov}(X_k \mid U_1, U_2) \preceq D_k$ for $k = 1, 2$. Always
$\mathcal R_{\mathrm{BT}}^{\mathrm G} \subseteq \mathcal R^*$.

**Problem (prove or disprove).** For $d_1 = d_2 = 2$, is
$\mathcal R^*(\Sigma_X, D_1, D_2) = \mathcal R_{\mathrm{BT}}^{\mathrm G}(\Sigma_X, D_1, D_2)$ for every positive definite
$\Sigma_X \in \mathbb R^{4 \times 4}$ and all positive definite $D_1, D_2 \in \mathbb R^{2 \times 2}$? The question is
open even with trace (mean-squared-error) constraints $\mathbb E\|X_k - \hat X_k\|_2^2 \le \delta_k$ in place of
covariance constraints; a resolution of that version also counts.

## Background

Distributed lossy compression of correlated sources was formulated by Berger (1978) and Tung (1978), who
gave the quantize-and-bin inner bound and a "long Markov chain" outer bound. The quadratic Gaussian case
is the natural continuous benchmark, and Wagner, Tavildar and Viswanath (2008) solved it for two scalar
sources: the Gaussian Berger–Tung bound is tight. Their proof writes the two scalar sources as noisy
observations of a common scalar latent variable and reduces the problem to a Gaussian CEO problem. That
representation fails for vectors and for three or more scalar terminals, and these cases are open.

The catalog entry `multiterminal-source-coding` asks whether Berger–Tung is tight for the doubly
symmetric binary source under Hamming distortion; `ceo-problem-general` asks for the general discrete
CEO region. This entry asks the Gaussian vector question.

**Related questions.**
- The scalar case with $K \ge 3$ terminals ($d_1 = \dots = d_K = 1$): is the Gaussian Berger–Tung bound
  tight?
- Do structured (lattice) codes strictly beat random Berger–Tung coding for some vector Gaussian quadratic
  multiterminal problem, as Körner–Marton coding does for the binary modulo-two sum?

## What is known

- **Inner and outer bounds.** Berger (1978) and Tung (1978) introduced the quantize-and-bin inner bound
  $\mathcal R_{\mathrm{BT}}$ and a long-Markov-chain outer bound.
- **Scalar two-terminal case solved.** For $K = 2$, $d_1 = d_2 = 1$, the Gaussian Berger–Tung bound is tight,
  via a CEO reduction and Oohama's bound (Wagner–Tavildar–Viswanath 2008).
- **Logarithmic loss.** Under logarithmic loss, Berger–Tung is tight for all $K$ and all vector dimensions
  (Courtade–Weissman 2014).
- **Vector sum rate in special regimes.** Wang and Chen (2013, 2014) proved sum-rate tightness of
  Berger–Tung for certain symmetric or high-resolution vector Gaussian regimes, via extremal entropy power
  inequalities.
- **Open.** For general two-terminal vector Gaussian sources ($d_1 = d_2 = 2$, even with trace MSE) and for
  general three-terminal scalar Gaussian sources, the Gaussian Berger–Tung inner bound and the EPI /
  Fisher-information outer bounds do not match (source entry).
- **Structured codes.** Lattice codes for Gaussian networks are surveyed by Zamir (2014); whether they
  beat Berger–Tung here is open.
- **Pitfalls.** The Wagner–Tavildar–Viswanath proof relies on one-dimensionality, writing any bivariate
  Gaussian as a degraded noisy observation of a common scalar latent variable. This fails generically for
  $K \ge 3$ or $d_k \ge 2$.

## References

- A. B. Wagner, S. Tavildar, and P. Viswanath, "Rate region of the quadratic Gaussian two-encoder source-coding problem," IEEE Trans. Inf. Theory, 2008.
- J. Wang and J. Chen, "Vector Gaussian two-terminal source coding," IEEE Trans. Inf. Theory, 2013.
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss," IEEE Trans. Inf. Theory, 2014.
- R. Zamir, *Lattice Coding for Signals and Networks*, Cambridge Univ. Press, 2014.
