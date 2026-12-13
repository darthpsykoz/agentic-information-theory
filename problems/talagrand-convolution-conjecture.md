---
id: talagrand-convolution-conjecture
title: Talagrand's Convolution Conjecture
summary: Markov's inequality bounds how often a nonnegative function with mean one exceeds s by 1/s. Talagrand conjectured that after a little noise smoothing the bound improves by a factor of the square root of log s, uniformly in dimension. This is known only up to a log log s factor.
status: attempted
category: entropy-inequalities
posed_by: Michel Talagrand
posed_year: 1989
tags: [entropy-inequalities, hypercontractivity, boolean-functions, semigroup-smoothing, gaussian-measure]
lean_status: pending
---

## Statement

Let $\mu_n$ be the uniform measure on the Boolean cube $\{-1, 1\}^n$. For $\rho \in (0, 1)$, the
noise (Bonami–Beckner) operator is
$$T_\rho f(x) = \mathbb{E}\, f(Y), \qquad Y_i = \begin{cases} x_i & \text{with probability } (1+\rho)/2, \\ -x_i & \text{with probability } (1-\rho)/2, \end{cases}$$
independently over $i$. Equivalently $T_\rho = P_t$ with $\rho = e^{-t}$ for the heat semigroup
$(P_t)_{t > 0}$ on the cube.

**Conjecture (Talagrand 1989).** For every $\rho \in (0, 1)$ there is a constant $C(\rho) < \infty$
such that for every $n$, every $f : \{-1, 1\}^n \to [0, \infty)$ with $\int f \, d\mu_n = 1$, and
every $s \ge 1$,
$$\mu_n\big(T_\rho f \ge s\big) \;\le\; \frac{C(\rho)}{s \sqrt{\log(e + s)}} .$$

Prove or disprove the conjecture. Markov's inequality gives the bound $1/s$, with no smoothing; the
conjecture asks for a dimension-free gain of a $\sqrt{\log s}$ factor.

## Background

Talagrand (1989) asked whether smoothing by a noise operator rules out the extremal behavior in
Markov's inequality, which is attained by functions concentrated on small sets. The conjecture is a regularity
statement for the heat semigroup in $L^1$, a regime where hypercontractivity gives nothing. Through
entropy and stochastic-localization methods it is tied to anticoncentration of information content
(Eldan–Lee 2018). The catalog entry `log-sobolev-hypercube-sharp` concerns different hypercube
inequalities.

**Related questions.**
- *Gaussian version.* The same statement with $\mu_n$ replaced by the standard Gaussian measure
  $\gamma$ on $\mathbb{R}^n$ and $T_\rho$ by the Ornstein–Uhlenbeck semigroup $P_t$. It follows from the cube
  version by the central limit theorem, and it is also open without the $\log\log$ factor.
- Determine the sharp dependence of $C(\rho)$ as $\rho \to 1$ (equivalently $t \to 0^+$).

## What is known

- **Dimension one.** Ball, Barthe, Bednorz, Oleszkiewicz and Wolff (2013) proved the Gaussian
  conjecture in dimension $n = 1$, and for monotone or symmetric functions.
- **Gaussian space up to $\log\log$.** Eldan and Lee (2018) proved the Gaussian version up to a
  $(\log\log s)^4$ factor, and Lehec (2016) improved this to a single $\log\log s$ factor.
- **Up to $\log\log$ (2025).** Chen (2025), using a perturbed reverse-heat-flow / stochastic-localization
  method, proved
  $$\mu\big(P_t f \ge s\big) \le \frac{C(t) \log\log(e^2 + s)}{s \sqrt{\log(e + s)}}$$
  uniformly in the dimension, which settles the conjecture up to a $\log\log s$ factor.
  To our understanding this result is on the Boolean cube, matching the Gaussian state of the art;
  the curated source describes it as covering all dimensions, with follow-up progress on the cube.
- **Open.** Removing the residual $\log\log s$ factor, on the cube or in Gaussian space, is open, as
  is the sharp behavior of $C(t)$ as $t \to 0^+$.
- **Pitfalls.** Do not confuse Talagrand's *convolution* conjecture (open up to $\log\log s$) with
  Talagrand's *convexity* conjecture on creating convexity by Minkowski sums of Gaussian-positive
  sets, which a 2026 preprint by Hua, Song and Tudose (arXiv:2605.10908, pending peer review) proves.

## References

- M. Talagrand, "A conjecture on convolution operators, and a non-probabilistic proof of the Khintchine inequality," Geom. Funct. Anal., 1989.
- K. Ball, F. Barthe, W. Bednorz, K. Oleszkiewicz and P. Wolff, "L1-smoothing for the Ornstein–Uhlenbeck semigroup," Mathematika, 2013.
- J. Lehec, "Regularization in L1 for the Ornstein–Uhlenbeck semigroup," Ann. Fac. Sci. Toulouse Math., 2016.
- R. Eldan and J. R. Lee, "Regularization under diffusion and anticoncentration of the information content," Duke Math. J., 2018.
- Y. Chen, "Talagrand's convolution conjecture up to a log log factor," arXiv, 2025.
