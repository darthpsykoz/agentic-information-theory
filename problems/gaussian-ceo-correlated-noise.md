---
id: gaussian-ceo-correlated-noise
title: Rate–Distortion Region of the Quadratic Gaussian CEO Problem with Correlated Sensor Noises
summary: Two sensors observe the same Gaussian signal through correlated Gaussian noises and separately compress their readings for a central estimator. With independent noises the optimal rates are known, but with correlated noises even the two-sensor region is unknown.
status: attempted
category: source-coding
posed_by: Toby Berger, Zhen Zhang and Harish Viswanathan (CEO problem)
posed_year: 1996
tags: [source-coding, ceo-problem, rate-distortion, berger-tung, distributed-source-coding, gaussian]
lean_status: pending
---

## Statement

Let $X \sim \mathcal N(0, \sigma_X^2)$ and, independently of $X$, $(Z_1, Z_2) \sim \mathcal N(0, \Sigma_Z)$ with
$$
\Sigma_Z = \begin{pmatrix} \sigma_1^2 & \rho \sigma_1 \sigma_2 \\ \rho \sigma_1 \sigma_2 & \sigma_2^2 \end{pmatrix},
\qquad \sigma_1, \sigma_2 > 0, \quad \rho \in (-1, 1) \setminus \{0\}.
$$
Sensor $\ell \in \{1, 2\}$ observes $Y_\ell^n$, where $Y_{\ell,t} = X_t + Z_{\ell,t}$ and the triples $(X_t, Z_{1,t}, Z_{2,t})$ are i.i.d. over $t$.
Sensor $\ell$ sends a message of rate $R_\ell$, computed from $Y_\ell^n$ alone, to a central decoder (the CEO), which outputs
$\hat X^n$ with $\frac1n \sum_{t=1}^n \mathbb E[(X_t - \hat X_t)^2] \le D$. Let $\mathcal R(D)$ be the closure of the achievable
rate pairs $(R_1, R_2)$.

The **Gaussian Berger–Tung inner bound** $\mathcal R_{\mathrm{BT}}^{\mathrm G}(D)$ is the closure of the convex hull of all
$(R_1, R_2)$ such that, for some Gaussian test channels $U_\ell = Y_\ell + N_\ell$ with $N_\ell \sim \mathcal N(0, q_\ell)$,
$N_1, N_2, (X, Z_1, Z_2)$ independent,
$$
R_1 \ge I(Y_1; U_1 \mid U_2), \quad R_2 \ge I(Y_2; U_2 \mid U_1), \quad R_1 + R_2 \ge I(Y_1, Y_2; U_1, U_2),
$$
and $\mathbb E[(X - \mathbb E[X \mid U_1, U_2])^2] \le D$. Always $\mathcal R_{\mathrm{BT}}^{\mathrm G}(D) \subseteq \mathcal R(D)$.

**Problem.** Determine $\mathcal R(D)$. In particular, prove or disprove that
$\mathcal R(D) = \mathcal R_{\mathrm{BT}}^{\mathrm G}(D)$ for all $\sigma_X, \sigma_1, \sigma_2 > 0$, $\rho \in (-1,1) \setminus \{0\}$ and $D > 0$.
The flagship instance is $\rho = 0.5$ with asymmetric rates.

## Background

The CEO problem of Berger, Zhang and Viswanathan (1996) models sensors that observe a common target through noisy
channels and report to a fusion center without communicating with each other. Its quadratic Gaussian version with
conditionally independent observations ($Y_1 - X - Y_2$) is completely solved (Prabhakaran–Tse–Ramchandran 2004;
Oohama 2005). Correlated sensor noise is natural in practice (common interference, shared environment), but it breaks the
conditional independence on which every known converse relies. The discrete binary CEO problem is the catalog entry
`ceo-problem-general`. The two-terminal Gaussian problem in which the decoder reconstructs both observations, rather than
the hidden source, is solved for scalars and open for vectors (`vector-gaussian-multiterminal-source-coding`).

**Related questions.**
- The same problem for $L \ge 3$ sensors with a general non-diagonal $\Sigma_Z$.
- Can structured (lattice) binning strictly improve on Gaussian Berger–Tung coding for some correlated-noise instance?

## What is known

- **Independent noises.** When $\Sigma_Z$ is diagonal, $\mathcal R(D)$ is known for all $L \ge 2$ and Gaussian Berger–Tung
  coding is optimal (Prabhakaran–Tse–Ramchandran 2004; Oohama 2005).
- **Correlated noises.** Once $\rho \ne 0$, even for $L = 2$, the Markov chain $Y_1 - X - Y_2$ fails. Wagner, Tavildar and
  Viswanath's (2008) scalar two-terminal result covers reconstructing $(Y_1, Y_2)$ separately, not reconstructing $X$ from
  noisy correlated views. Chen and Wagner (2008) and Yang and Xiong (2012) derived Berger–Tung inner bounds and genie / EPI
  outer bounds that match only in special symmetric or high-rate limits.
- **Open.** For $L = 2$ with $\rho = 0.5$ at asymmetric rates, Gaussian Berger–Tung inner bounds strictly trail the known
  outer bounds. Whether Gaussian test channels are optimal, or structured/lattice binning improves on Berger–Tung, is open
  (source entry).
- **Pitfalls.** Do not apply the closed-form CEO region of Oohama (2005) or Prabhakaran–Tse–Ramchandran (2004) when the
  sensor noises are correlated: their converse relies on the conditional independence $Y_1 - X - Y_2$.

## References

- Y. Oohama, "Rate-distortion theory for Gaussian multiterminal source coding systems with several side informations at the decoder," IEEE Trans. Inf. Theory, 2005.
- V. Prabhakaran, D. Tse, and K. Ramchandran, "Rate region of the quadratic Gaussian CEO problem," Proc. IEEE ISIT, 2004.
- J. Chen and A. B. Wagner, "Vector Gaussian CEO problem" / "A new outer bound on the rate-distortion region of the Gaussian CEO problem," Proc. IEEE ISIT, 2008.
- Y. Yang and Z. Xiong, "On the generalized Gaussian CEO problem," IEEE Trans. Inf. Theory, 2012.
