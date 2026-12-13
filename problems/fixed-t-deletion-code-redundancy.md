---
id: fixed-t-deletion-code-redundancy
title: Optimal Redundancy of Two-Deletion-Correcting Binary Codes
summary: Codes that correct a fixed number t of adversarial bit deletions need about c·log n redundant bits. For one deletion the optimal constant is known, but for two deletions it lies between 2 and 3 (the 3 from a 2026 preprint). What is the right constant?
status: attempted
category: coding-theory
posed_by: Vladimir I. Levenshtein
posed_year: 1966
tags: [coding-theory, deletion-codes, synchronization, redundancy, varshamov-tenengolts]
lean_status: pending
---

## Statement

For $x \in \{0, 1\}^n$ and $t \ge 1$, let $B_t(x)$ be the set of strings of length $n - t$ obtained
from $x$ by deleting $t$ bits. A code $C \subseteq \{0, 1\}^n$ **corrects $t$ deletions** if
$B_t(x) \cap B_t(y) = \emptyset$ for all distinct $x, y \in C$; equivalently, it corrects any
combination of $t$ insertions and deletions (Levenshtein 1966). Let $D_t(n)$ be the largest size
of such a code, and define the optimal redundancy
$$r_t(n) = n - \log_2 D_t(n).$$
Let $c_t^- = \liminf_{n \to \infty} r_t(n)/\log_2 n$ and $c_t^+ = \limsup_{n \to \infty} r_t(n)/\log_2 n$.

**Problem.** For $t = 2$, prove that $\lim_{n \to \infty} r_2(n)/\log_2 n$ exists and determine its
value $c_2$. Known: $2 \le c_2^- \le c_2^+ \le 3$, where the upper bound $3$ is from an unrefereed
2026 preprint (the classical upper bound is $4$). In particular, decide whether $c_2 = 2$, matching
the sphere-packing lower bound.

## Background

Deletion-correcting codes are the basic tool against synchronization errors, with applications
from DNA storage to racetrack memories. For one deletion the problem is solved:
Varshamov–Tenengolts codes have redundancy $\log_2(n+1)$, matching Levenshtein's lower bound. For
$t \ge 2$ the sphere-packing lower bound $t \log_2 n$ and the greedy (Gilbert–Varshamov) upper
bound $2t \log_2 n$ differ by Levenshtein's factor of $2$, and until 2026 no code of any kind,
explicit or not, beat the greedy bound. This entry concerns a fixed number of deletions as
$n \to \infty$. The regime where the number of deletions grows linearly in $n$ is the catalog entry
`edit-distance-code-capacity`.

**Related questions.**
- Determine $c_t$ for every fixed $t \ge 3$; known $c_t \in [t, 2t - 1]$ existentially (the upper
  bound from the same unrefereed preprint).
- Close the gap between explicit constructions, $(4t - 1)\log_2 n$, and the existential bounds.
- The same questions for systematic encoders, with redundancy $r_t^{\mathrm{sys}}(n)$.

## What is known

- **$t = 1$.** Varshamov–Tenengolts (1965) codes achieve $r_1(n) \le \log_2(n + 1)$, and Levenshtein
  (1966) proved $r_1(n) \ge \log_2 n - O(1)$, so $c_1 = 1$.
- **Sphere-packing lower bound.** $r_t(n) \ge t \log_2 n - O_t(1)$ for fixed $t$ (Levenshtein
  1966). For $t = 2$, Kulkarni and Kiyavash (2013) refined this to $2 \log_2 n - O(1)$ via hypergraph
  matching, still giving $c_t \ge t$.
- **Greedy upper bound.** Gilbert–Varshamov-type packing in the deletion confusability graph gives
  $r_t(n) \le 2t \log_2 n - O_t(1)$, so $c_t \le 2t$ (Levenshtein 1966).
- **Explicit codes.** Guruswami and Håstad (2021) gave explicit two-deletion codes with redundancy
  $4 \log_2 n + O(\log \log n)$, matching the greedy bound. Sima and Bruck (2021) gave explicit
  $t$-deletion codes with redundancy $(4t - 1)\log_2 n + o(\log n)$.
- **Beyond the greedy bound (unrefereed).** En Gad (arXiv:2609.19493, September 2026, preprint)
  uses linear hashing of substring counts to show $r_t(n) \le (2t - 1)\log_2 n + O_t(1)$
  existentially, so $c_2 \in [2, 3]$. Grishin and Zabokritskiy (arXiv:2609.38259) give
  large-alphabet systematic two-deletion codes with $3$ redundant symbols.
- **Pitfall.** Guruswami–Håstad (2021) matched the greedy bound $4\log_2 n$, not the sphere-packing
  bound $2\log_2 n$. If En Gad's preprint is correct, $4 \log_2 n$ is no longer even the best known
  existential upper bound for $t = 2$.

## References

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals,"
  Sov. Phys. Dokl., 1966.
- A. A. Kulkarni and N. Kiyavash, "Nonasymptotic upper bounds for deletion correcting codes," IEEE
  Trans. Inf. Theory, 2013.
- V. Guruswami and J. Håstad, "Explicit two-deletion codes with redundancy matching the existential
  bound," IEEE Trans. Inf. Theory, 2021.
- J. Sima and J. Bruck, "On optimal $k$-deletion correcting codes," IEEE Trans. Inf. Theory, 2021.
- En Gad, "Polynomially larger deletion codes by linear hashing of substring counts,"
  arXiv:2609.19493, 2026 (unrefereed).
