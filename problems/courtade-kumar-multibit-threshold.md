---
id: courtade-kumar-multibit-threshold
title: Multi-Bit Courtade–Kumar Problem — the Smallest Number of Bits Where Dictators Fail
summary: "One bit of a noisy-observed binary string is best summarised by a single coordinate. For k-bit summaries, structured quantizers beat k coordinates once k reaches 8. The question is the smallest k at which coordinates stop being optimal; even k = 2 is open."
status: attempted
category: entropy-inequalities
posed_by: Mahdavifar and Beirami (multi-bit extension of Courtade and Kumar)
posed_year: 2026
tags: [entropy-inequalities, boolean-functions, noise-stability, mutual-information, quantization]
lean_status: pending
---

## Statement

Let $n \ge 1$, let $X \sim \mathrm{Uniform}(\{-1,1\}^n)$, and let $Y$ be the output of a
memoryless binary symmetric channel $\mathsf{BSC}(p)$, $p \in (0, 1/2)$, with input $X$
(each coordinate is flipped independently with probability $p$). Let $h_2$ be the binary
entropy function in bits. For an integer $k \ge 1$, a **$k$-bit quantizer** is any function
$f : \{-1,1\}^n \to \{-1,1\}^k$. The $k$-dictator $f(x) = (x_1, \dots, x_k)$ (with $n \ge k$)
achieves
$$I(f(X); Y) = k\,(1 - h_2(p)).$$
Say that **dictators fail at $k$** if there exist $n$, $p \in (0,1/2)$ and a $k$-bit
quantizer $f$ with
$$I(f(X); Y) > k\,(1 - h_2(p)).$$
Define
$$k^* = \min\{k \ge 2 : \text{dictators fail at } k\}.$$

**Problem.** Determine $k^*$. Equivalently, find the smallest $k$ for which the bound
$I(f(X);Y) \le k(1 - h_2(p))$ fails for some $n$, $p$ and $f$. The known results below give
$2 \le k^* \le 8$. The first concrete target is $k = 2$: prove or disprove that
$I(f_1(X), f_2(X); Y) \le 2(1 - h_2(p))$ for all $n \ge 2$, all $p \in (0,1/2)$ and all
Boolean $f_1, f_2$.

## Background

The Courtade–Kumar conjecture asked whether a single coordinate is the most informative
one-bit function of a uniform binary string observed through a BSC. The 2026 proofs of
that conjecture (see the catalog entry `courtade-kumar`) prompt the natural multi-bit
question: when $k$ bits may be extracted, are $k$ coordinates still optimal? Mahdavifar
and Beirami (2026) showed that the answer is no for large $k$. Structured quantizers
built from error-correcting codes, such as shortened Hamming partitions of the cube,
beat $k$-dictators once $k \ge 8$. So there is a transition, and its location is unknown.

The set of $k$ at which dictators fail is upward closed. If $f$ beats dictators at $k$,
then appending a fresh coordinate, $f'(x, x_{n+1}) = (f(x), x_{n+1})$, beats dictators at
$k+1$, because the new coordinate is independent of the old ones and contributes exactly
$1 - h_2(p)$. Hence $k^*$ is a genuine threshold. This problem is distinct from the
$q$-ary one-symbol conjecture (catalog entry `courtade-kumar-qary`), where the channel
alphabet and the output alphabet both have size $q \ge 3$; here the channel is binary and
the output has $2^k$ values.

**Related questions.** Characterize the optimal $k$-bit quantizers for $k = 2$ and
$k = 3$. Determine for which $(n, p)$ dictators fail at a given $k \ge k^*$.

## What is known

- **$k = 1$ (the binary Courtade–Kumar conjecture):** $I(f(X);Y) \le 1 - h_2(p)$ for all
  $n$, $p$ and Boolean $f$. Proved in September 2026 preprints, independently by Chen,
  Gohari, Javanmard, Lin et al. (2026, arXiv:2609.24931), Mahdavifar and Beirami (2026,
  arXiv:2609.26444), and Ky and Tran (2026, arXiv:2609.31797). Earlier partial results:
  small-noise and high-noise observations by Courtade and Kumar (2014), the high-noise
  regime by Samorodnitsky (2016), and Pichler, Piantanida and Matz (2018).
- **$k \ge 8$: dictators fail.** Mahdavifar and Beirami (2026, arXiv:2609.26444) show that
  structured error-correcting quantizers, such as shortened Hamming partitions of the
  hypercube, achieve $I(f(X);Y) > k(1 - h_2(p))$ for $k \ge 8$. Hence $k^* \le 8$.
- **Open range:** combining the two bullets above, $k^* \in \{2, \dots, 8\}$. As of
  December 2026 no case $2 \le k \le 7$ is settled; even $k = 2$ is open.
- **Pitfalls.** Do not state the $k = 1$ binary conjecture as open; it is settled in the
  September 2026 preprints. Do not confuse this multi-bit binary problem with the $q$-ary
  one-symbol conjecture `courtade-kumar-qary`.

## References

- T. A. Courtade and G. R. Kumar, "Which Boolean functions maximize mutual information on
  noisy inputs?" IEEE Trans. Inf. Theory, 2014.
- A. Samorodnitsky, "On the entropy of a noisy function," IEEE Trans. Inf. Theory, 2016.
- Z. Chen, A. Gohari, A. Javanmard, H. Lin et al., "A proof of the most informative Boolean
  function conjecture," arXiv:2609.24931, 2026.
- H. Mahdavifar and A. Beirami, "Courtade–Kumar conjecture and multibit extensions,"
  arXiv:2609.26444, 2026.
- V. K. Ky and T. Tran, "Stability of the Courtade–Kumar inequality," arXiv:2609.31797, 2026.
