---
id: learning-sparse-parities-with-noise
title: Time Complexity of Learning Sparse Parities with Noise
summary: A hidden parity of k out of n bits is observed through random examples whose labels are flipped with constant probability. Few samples suffice in principle, but the best algorithms take about n to the 0.8k time. What is the true exponent? The dense version is equally open.
status: attempted
category: coding-theory
posed_by: Avrim Blum, Adam Kalai, and Hal Wasserman
posed_year: 2003
tags: [learning-parity-with-noise, decoding-random-linear-codes, statistical-computational-gap, sparse-parity, cryptography]
lean_status: pending
---

## Statement

Fix a noise rate $\eta \in (0, 1/2)$. An unknown $s \in \mathbb{F}_2^n$ with Hamming weight exactly
$k$ is observed through i.i.d. examples $(a_i, \langle a_i, s \rangle \oplus e_i)$, where
$a_i \sim \mathrm{Unif}(\mathbb{F}_2^n)$ and $e_i \sim \mathrm{Bern}(\eta)$ are independent. An
algorithm may draw as many examples as it likes and must output $s$ with probability at least
$2/3$. For fixed $k$ and $\eta$ let
$$c(\eta) = \inf\bigl\{c : \exists\, C = C(\eta)\ \forall k, n:\ \text{$k$-sparse parity with noise rate $\eta$ is learnable in time } C\, n^{c k + C}\bigr\},$$
where the constant $C$ may depend on $\eta$ and $c$ but not on $k$ or $n$.

**Problem.** Determine $c(\eta)$. In particular, decide whether $c(\eta) = 0$, i.e. whether
$n^{o(k)}$-time algorithms exist, or prove an $n^{\Omega(k)}$ lower bound in a model of computation
broader than statistical queries and bounded-memory streaming. The information-theoretic sample
requirement is only $m = \Theta\bigl(k \log(n/k)/(1 - 2\eta)^2\bigr)$.

## Background

Learning parity with noise (LPN) is equivalent to decoding a random binary linear code on the
binary symmetric channel $\mathrm{BSC}(\eta)$. It is a central hardness assumption in cryptography
and a canonical example of a statistical–computational gap: in the noiseless case ($\eta = 0$)
Gaussian elimination solves both dense and sparse parity in $O(n^3)$ time, while any constant noise
is widely conjectured, though unproven, to cause a discontinuous jump in computational difficulty.

**Related question (dense LPN; from the source).** For arbitrary $s \in \mathbb{F}_2^n$ at constant
noise $\eta$, is time $2^{\Theta(n/\log n)}$ optimal for recovering $s$, or does a
$2^{o(n/\log n)}$-time algorithm exist, even with unlimited samples? No unconditional
super-polynomial general-circuit lower bound is known.

## What is known

- **Information-theoretic sample complexity:** maximum-likelihood decoding recovers $s$ from
  $m = \Theta(n/(1 - H_2(\eta)))$ samples in the dense case ($\Theta(n/(1-2\eta)^2)$ at high noise)
  and $\Theta(k \log(n/k)/(1-2\eta)^2)$ samples in the sparse case (source).
- **Dense LPN algorithms:** Blum, Kalai and Wasserman (2003) reduced brute-force $2^n$ to
  $2^{O(n/\log n)}$ time and samples; Lyubashevsky (2005) gave $2^{O(n/\log\log n)}$ time with only
  $m = n^{1+\varepsilon}$ samples.
- **Sparse LPN algorithms:** Valiant (2015) broke the trivial $O(n^k)$ barrier to $O(n^{0.80k})$
  via fast matrix multiplication; Grigorescu, Reyzin and Vempala achieved
  $n^{(1 + 4\eta^2 + o(1))k/2}$, which beats $n^{0.80k}$ at small $\eta$ (source).
- **Restricted lower bounds:** statistical query algorithms require $\Omega(n^{k/2})$ queries, and
  bounded-memory streaming learners face sharp time–space tradeoffs (Raz 2018; Garg, Raz and
  Tal 2018).
- **Pitfalls:** distinguish constant $\eta$ from low-noise LPN ($\eta = n^{-c}$), where sampling $n$
  noise-free equations succeeds in $e^{O(\eta n)}$ time; Arora–Ge linearization needs structured or
  bounded-error noise, as in LWE, rather than plain $\mathrm{Bern}(\eta)$ noise (source).

## References

- A. Blum, A. Kalai, and H. Wasserman, "Noise-tolerant learning, the parity problem, and the
  statistical query model," J. ACM, 2003.
- V. Lyubashevsky, "The parity problem in the presence of noise, decoding random linear codes, and
  the subset sum problem," RANDOM, 2005.
- G. Valiant, "Finding correlations in subquadratic time, with applications to learning parities
  and the closest pair problem," J. ACM, 2015.
- R. Raz, "Fast learning requires good memory: A time–space lower bound for parity learning,"
  J. ACM, 2018.
