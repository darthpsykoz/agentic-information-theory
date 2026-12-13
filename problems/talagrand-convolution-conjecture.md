---
id: talagrand-convolution-conjecture
title: Talagrand's Convolution Conjecture
summary: Lu, Guo and Fang proved Talagrand's dimension-free Boolean tail bound in 2026, and Shaposhnikov gave a second proof with explicit constants. The exact optimal Boolean constant remains open.
status: solved-externally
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

The original question was to prove or disprove the conjecture. Markov's inequality
gives the bound $1/s$. The conjecture asks for a dimension-free improvement
by a factor of $\sqrt{\log s}$.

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
  version by the central limit theorem and was proved directly by Lehec in 2016.
- Determine the sharp dependence of $C(\rho)$ as $\rho \to 1$ (equivalently $t \to 0^+$).

## What is known

- **Gaussian case (2016).** Ball, Barthe, Bednorz, Oleszkiewicz and Wolff
  handled dimension one in 2013. Eldan and Lee obtained an all-dimensional
  bound with a $(\log\log s)^4$ loss. [Lehec's 2016 paper](https://www.numdam.org/articles/10.5802/afst.1492/)
  proved the Gaussian conjecture with the full square-root-of-log gain.
- **Boolean case (2026).** [Chen](https://arxiv.org/abs/2511.19374) obtained
  an iterated-logarithm loss. [Lu, Guo and Fang, Theorem 1.1](https://arxiv.org/html/2608.15515v1)
  proved the conjecture for closed tails, with a public
  [external Lean formalization](https://github.com/junwei-lu/TalagrandConvolutionConjecture).
  [Shaposhnikov, Theorem 3.3](https://arxiv.org/html/2609.11290v2)
  gave a second proof with constant $\sqrt{(1+\rho)/(1-\rho)}$
  when the logarithm in the denominator is $\log s$ and $s>1$.
  Taking thresholds up to $s$ proves the bound for closed tails.
  Markov's inequality for $1\le s\le e$ and
  $\log(e+s)\le2\log s$ for $s\ge e$ give the formulation above.
- **Finite-state extension (2026).** [Marsh, Theorem 1](https://arxiv.org/html/2611.14869v1)
  proved the dimension-free tail estimate for tensor powers of any
  irreducible finite-state Markov semigroup at each positive time.
- **Open quantitative question.** For an optimal Boolean constant $C_*(\rho)$
  in the $\log s$ normalization, [Song's 2026 preprint abstract](https://ssrn.com/abstract=7462079)
  reports that the lower and upper limits of
  $C_*(\rho)/\sqrt{(1+\rho)/(1-\rho)}$ as $\rho\uparrow1$ lie between
  $0.3570$ and $0.3577$. The exact coefficient and the exact optimal
  all-threshold constant remain undetermined.

## References

- M. Talagrand, [“A conjecture on convolution operators, and a non-Dunford–Pettis operator on L¹”](https://michel.talagrand.net/prizes/convolution/10.pdf), Israel J. Math., 68, 82–88, 1989.
- K. Ball, F. Barthe, W. Bednorz, K. Oleszkiewicz and P. Wolff, "L1-smoothing for the Ornstein–Uhlenbeck semigroup," Mathematika, 2013.
- J. Lehec, "Regularization in L1 for the Ornstein–Uhlenbeck semigroup," Ann. Fac. Sci. Toulouse Math., 2016.
- R. Eldan and J. R. Lee, "Regularization under diffusion and anticoncentration of the information content," Duke Math. J., 2018.
- Y. Chen, "Talagrand's convolution conjecture up to loglog via perturbed reverse heat," arXiv:2511.19374, v2, 2026.
