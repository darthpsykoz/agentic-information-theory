---
id: qary-adversarial-deletion-threshold
title: Zero-Rate Threshold of q-ary Adversarial Insertion–Deletion Codes
summary: What is the largest fraction of adversarial insertions and deletions that positive-rate codes over a q-letter alphabet can correct? For the four-letter DNA alphabet the answer lies between two thirds and just under three quarters; for large alphabets even the leading constant is unknown.
status: attempted
category: coding-theory
posed_by: Boris Bukh, Venkatesan Guruswami and Johan Håstad
posed_year: 2017
tags: [coding-theory, deletion-codes, insertion-deletion, zero-rate-threshold, synchronization, dna-storage]
lean_status: pending
---

## Statement

Fix an integer $q \ge 3$ and the alphabet $[q] = \{0, 1, \dots, q-1\}$. For $x, y \in [q]^n$ let $\mathrm{LCS}(x, y)$ be the length of a longest
common subsequence. A code $C \subseteq [q]^n$ corrects $t$ adversarial deletions, equivalently any $t$ adversarial insertions and
deletions in total (Levenshtein 1966), if and only if $n - \mathrm{LCS}(x, y) > t$ for all distinct $x, y \in C$. Let $M_q(n, t)$ be the
largest size of such a code, and for $\delta \in (0, 1)$
$$
R_q(\delta) = \limsup_{n \to \infty} \frac1n \log_q M_q(n, \lfloor \delta n \rfloor), \qquad \delta_0(q) = \sup\{\delta : R_q(\delta) > 0\}.
$$

**Problem.** Determine $\delta_0(4)$. It is known that $2/3 \le \delta_0(4) < 3/4$. In particular, prove or disprove that
$\delta_0(4) = 2/3$, the Bukh–Guruswami–Håstad lower bound.

## Background

Insertions and deletions are the dominant errors in synchronization and in DNA synthesis and sequencing, where the
alphabet has four letters. For the binary alphabet the zero-rate threshold is the catalog entry `edit-distance-code-capacity`
($\sqrt2 - 1 \le \delta_0(2) < 1/2$). For larger alphabets the same phenomenon occurs: a simple argument shows that no positive
rate is possible beyond $1 - 1/q$, the best constructions stop at $1 - 2/(q + \sqrt q)$, and Guruswami, He and Li (2023) showed
that the trivial upper bound is not tight. This entry asks for the threshold over the DNA alphabet; the random-deletion
channel over $q$ letters, where positive capacity persists for every deletion probability below 1, is the different entry
`qary-deletion-channel`.

**Related questions.**
- Determine $\delta_0(3)$; the known bounds are $1 - 2/(3 + \sqrt3) \approx 0.577 \le \delta_0(3) < 2/3$.
- Determine $\lim_{q \to \infty} q\,(1 - \delta_0(q))$, if it exists; it lies in $[1 + 2\varepsilon, 2]$ for a small constant $\varepsilon > 0$.
- Explicit polynomial-time codes with $1 - \delta = O(1/q)$ at positive rate.

## What is known

- **Trivial upper bound.** $\delta_0(q) \le 1 - 1/q$: the adversary can delete all symbols except the most frequent one in each
  codeword, leaving monochromatic strings (source entry).
- **Binary case.** $\sqrt2 - 1 \le \delta_0(2)$ (Bukh–Guruswami–Håstad 2017) and $\delta_0(2) < 1/2$ (Guruswami–He–Li 2023); see
  `edit-distance-code-capacity`.
- **Lower bound for $q \ge 3$.** $\delta_0(q) \ge 1 - \frac{2}{q + \sqrt q}$ (Bukh–Guruswami–Håstad 2017). This settles the order
  $1 - \delta_0(q) = \Theta(1/q)$, with $1 \le q(1 - \delta_0(q)) \le 2$, and gives $\delta_0(4) \ge 2/3$.
- **Strict upper bound.** Guruswami, He and Li (2023) showed $\delta_0(q) \le 1 - \frac{1 + 2\varepsilon}{q}$ for a small positive constant
  $\varepsilon$, so the trivial bound $1 - 1/q$ is not tight (source entry).
- **Explicit codes.** Haeupler and Shahrasbi (2021) gave explicit polynomial-time codes approaching $1 - O(1/\sqrt q)$ via
  synchronization strings. Guruswami and Wang (2017) constructed deletion codes in the high-noise and high-rate regimes.
- **Open.** For $q = 4$, $\delta_0(4) \in [2/3, 3/4 - \varepsilon]$, and the exact constant $\lim_{q \to \infty} q(1 - \delta_0(q)) \in [1 + 2\varepsilon, 2]$
  and explicit codes achieving $1 - O(1/q)$ are open (source entry).
- **Pitfalls.** Distinguish adversarial worst-case insertions and deletions, bounded by $1 - 1/q$ (a barrier even for list decoding
  of deletions), from random i.i.d. deletions, where positive capacity persists for every deletion probability $d < 1$.

## References

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals," Soviet Physics Doklady, 1966.
- B. Bukh, V. Guruswami, and J. Håstad, "An improved bound on the fraction of correctable deletions," IEEE Trans. Inf. Theory, 2017.
- V. Guruswami and C. Wang, "Deletion codes in the high-noise and high-rate regimes," IEEE Trans. Inf. Theory, 2017.
- B. Haeupler and A. Shahrasbi, "Synchronization strings and codes for insertions and deletions — a survey," IEEE Trans. Inf. Theory, 2021.
- V. Guruswami, X. He, and R. Li, "The zero-rate threshold for adversarial bit-deletions is less than 1/2," IEEE Trans. Inf. Theory, 2023.
