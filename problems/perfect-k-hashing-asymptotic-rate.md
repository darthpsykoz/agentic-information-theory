---
id: perfect-k-hashing-asymptotic-rate
title: Asymptotic Rate of Perfect k-Hashing for Large k
summary: A perfect k-hash code is a set of strings over k symbols in which any k strings are told apart by some position where all their symbols differ. Its best rate decays roughly like e to the minus k, but the known upper and lower bounds differ by a factor of order k squared.
status: attempted
category: zero-error
posed_by: Michael L. Fredman and János Komlós; János Körner and Katalin Marton
posed_year: 1984
tags: [zero-error, perfect-hashing, hash-codes, list-decoding, combinatorics, asymptotics]
lean_status: pending
---

## Statement

For integers $b \ge k \ge 3$, a **$(b, k)$-hash code** of length $n$ is a set
$C \subseteq [b]^n$ such that for every $k$ distinct codewords there is a coordinate $i$ at which
their $i$-th symbols are $k$ mutually distinct values. For $b = k$ (perfect $k$-hashing) let
$M_k(n)$ be the largest size of such a code and
$$
R_k = \limsup_{n \to \infty} \frac{1}{n} \log_2 M_k(n).
$$
Known bounds, from random coding (Körner and Marton 1988) and from Fredman and Komlós (1984), are
$$
\frac{1}{k-1} \log_2 \frac{1}{1 - k!/k^k} \;\le\; R_k \;\le\; \frac{k!}{k^{k-1}} .
$$
As $k \to \infty$ the left side is $\Theta(k^{-1/2} e^{-k})$ and the right side is
$\Theta(k^{3/2} e^{-k})$; their ratio is asymptotic to $k(k-1)\ln 2$.

**Problem.** Determine the asymptotic order of $R_k$ as $k \to \infty$: find an explicit function
$f$ with $R_k = \Theta(f(k))$. In particular, decide whether $R_k = \Theta(k^{-1/2} e^{-k})$, the
order of the random-coding bound. An answer is a pair of upper and lower bounds on $R_k$ that
agree up to a constant factor for all large $k$, with proofs.

## Background

Perfect hashing asks for few functions from a large set into $b$ buckets such that every $k$-set
is mapped injectively by one of them. Fredman and Komlós (1984) gave the first information-
theoretic lower bound on the number of functions needed, and Körner (1986, 1987) recast the
question as a zero-error list-decoding capacity: $R_k$ is the zero-error capacity with list size
$k - 1$ of the channel on $k$ symbols in which each input can produce any other symbol. Körner
and Marton (1988) asked whether random coding is optimal. The case $k = 3$ (trifferent codes) is
the catalog entry `list-decoding-zero-error-capacity` and the case $k = 4$ is
`perfect-hashing-four-capacity`. This entry asks for the behaviour as $k$ grows.

**Related questions.** (i) Determine $R_k$ exactly for any fixed $k \ge 5$. (ii) Determine tight
rates for general $(b, k)$-hashing with $b > k$.

## What is known

- **Random coding:** Körner and Marton (1988): $R_k \ge \frac{1}{k-1}\log_2 \frac{1}{1 - k!/k^k}$,
  which is $\Theta(k^{-1/2} e^{-k})$.
  For each fixed $k$ this bound has since been beaten (Xing and Yuan 2023 for $k = 4$; Li and Shi
  2026, unrefereed, for every $k \ge 3$; see `perfect-hashing-four-capacity`), but no improvement
  of its order in $k$ is known.
- **Fredman–Komlós upper bound:** Fredman and Komlós (1984): $|C| \le 2^{n k!/k^{k-1} + o(n)}$, so
  $R_k \le k!/k^{k-1} = \Theta(k^{3/2} e^{-k})$. The ratio to the random-coding bound grows like
  $k(k-1)\ln 2$.
- **Beating Fredman–Komlós:** Guruswami and Riazanov (2020) proved, through polynomial and simplex
  optimization, that the Fredman–Komlós bound is not tight for every $k \ge 4$. Costa and Dalai
  (2021) tightened the upper bounds further, and Dalai, Guruswami and Radhakrishnan (2020) did so
  for $k = 4$. Per the curated source, these improvements are by constant factors, so the
  polynomial-in-$k$ gap between the two orders remains.
- **Exact values:** $R_k$ is unknown for every $k \ge 3$.
- **Pitfalls.** Do not cite Fredman–Komlós (1984) as the best upper bound for $k \ge 5$: it was
  beaten by Guruswami and Riazanov (2020) and Costa and Dalai (2021). The cases $k = 3$ and $k = 4$
  are tracked in separate catalog entries.

## References

- M. L. Fredman and J. Komlós, "On the size of separating systems and families of perfect hash
  functions," SIAM J. Algebraic Discrete Methods, 1984.
- J. Körner and K. Marton, "New bounds for perfect hashing via information theory," Eur. J.
  Combin., 1988.
- V. Guruswami and A. Riazanov, "Beating Fredman–Komlós for perfect $k$-hashing," J. Combin.
  Theory Ser. A, 2020.
- S. Costa and M. Dalai, "New bounds for perfect $k$-hashing," Discrete Appl. Math., 2021.
