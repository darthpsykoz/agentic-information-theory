---
id: explicit-rip-matrices
title: Explicit Restricted Isometry Matrices Beyond the Square-Root Bottleneck
summary: Random matrices let compressed sensing recover any sparse signal from few measurements, with sparsity almost as large as the number of measurements. Explicit constructions only reach about its square root. Can a deterministic matrix beat that bottleneck by a visible margin?
status: attempted
category: coding-theory
posed_by: Jean Bourgain, Stephen Dilworth, Kevin Ford, Sergei Konyagin, and Denka Kutzarova (as the square-root bottleneck)
posed_year: 2011
tags: [compressed-sensing, restricted-isometry-property, derandomization, equiangular-tight-frames, explicit-constructions]
lean_status: pending
---

## Statement

A matrix $A \in \mathbb{R}^{m \times n}$ satisfies the **restricted isometry property**
$\mathrm{RIP}(k, \delta)$ if
$$(1 - \delta)\|x\|_2^2 \le \|Ax\|_2^2 \le (1 + \delta)\|x\|_2^2$$
for every $x \in \mathbb{R}^n$ with at most $k$ nonzero entries. A family of matrices
$A_n \in \mathbb{R}^{m(n) \times n}$ is **explicit** if a deterministic algorithm outputs $A_n$ in
time polynomial in $n$.

**Problem.** Construct an explicit family $A_n \in \mathbb{R}^{m \times n}$ with $m = o(n)$ that
satisfies $\mathrm{RIP}(k, \delta)$ for a fixed constant $\delta \in (0, 1)$ and sparsity
$k = \Omega(m^{0.51})$, or more ambitiously $k = \Omega(m^{2/3})$ or $k = m^{1 - o(1)}$. An answer is an explicit family with a
proof of the RIP at the stated sparsity.

## Background

Random sub-Gaussian matrices satisfy $\mathrm{RIP}(k, \delta)$ with
$m = O(k \log(n/k)/\delta^2)$, i.e. $k = \Omega(m/\log(n/m))$ (Candès and Tao 2005), which
guarantees uniform recovery of all $k$-sparse vectors. Deterministic constructions based on
coherence and the Welch bound, such as DeVore's (2007) and equiangular tight frames, stall at the
**square-root bottleneck** $k = O(\sqrt m)$. Derandomizing the RIP is a central problem in
compressed sensing and connects to additive combinatorics and to clique numbers of Paley graphs.

**Related question (from the source).** Achieve $k = \Omega(m/\mathrm{polylog}(n))$ explicitly,
matching random matrices up to polylogarithmic factors.

## What is known

- **Random matrices:** optimal $m = O(k \log(n/k)/\delta^2)$ (Candès and Tao 2005).
- **Square-root bottleneck:** coherence/Welch-bound constructions (DeVore 2007; equiangular tight
  frames) give only $k = O(\sqrt m)$ (source; Bandeira, Fickus, Mixon and Wong 2013).
- **Breaking the bottleneck:** Bourgain, Dilworth, Ford, Konyagin and Kutzarova (2011) used
  additive combinatorics to construct explicit matrices with $k = \Omega(m^{1/2 + \varepsilon_0})$
  for a tiny constant $\varepsilon_0 > 0$; this was refined slightly by Mixon (2015) and by
  Bandeira, Mixon and Moreira (2017).
- **Paley equiangular tight frames:** certifying the RIP of Paley ETFs beyond the bottleneck is tied
  to the open problem of the clique number of Paley graphs; Bandeira, Mixon and Moreira (2017)
  give a construction conditional on a number-theoretic conjecture.
- **Certification is hard:** deciding whether a given matrix satisfies $\mathrm{RIP}(k, \delta)$ is
  NP-hard (Bandeira, Dobriban, Mixon and Sawin 2013).
- **Pitfalls:** distinguish deterministic RIP matrices (uniform recovery of *all* $k$-sparse $x$)
  from non-uniform recovery (a fixed $x$, with high probability) and from $\ell_1$-RIP expander
  matrices (Berinde et al. 2008), which achieve $\ell_1$-RIP with $m = O(k \log(n/k))$ but not
  Euclidean $\ell_2$-RIP (source).

## References

- E. J. Candès and T. Tao, "Decoding by linear programming," IEEE Trans. Inf. Theory, 2005.
- J. Bourgain, S. Dilworth, K. Ford, S. Konyagin, and D. Kutzarova, "Explicit constructions of RIP
  matrices and related problems," Duke Math. J., 2011.
- A. S. Bandeira, M. Fickus, D. G. Mixon, and P. Wong, "The road to deterministic matrices with the
  restricted isometry property," J. Fourier Anal. Appl., 2013.
- A. S. Bandeira, D. G. Mixon, and J. Moreira, "A conditional construction of restricted
  isometries," Int. Math. Res. Not., 2017.
