---
id: burst-deletion-code-redundancy
title: Optimal Redundancy of Codes Correcting a Burst of at Most b Deletions
summary: Ye and Ge's October 2026 preprint gives a code correcting any one burst of up to b deletions with log n plus a constant number of redundant bits for fixed b. The limiting additive constant is one bit for b = 2 and remains open for b ≥ 3.
status: solved-externally
category: coding-theory
posed_by: Clayton Schoeny, Antonia Wachter-Zeh, Ryan Gabrys and Eitan Yaakobi; Andreas Lenz and Nikita Polyanskii
posed_year: 2017
tags: [coding-theory, deletion-codes, burst-errors, synchronization, redundancy]
lean_status: pending
---

## Statement

Fix an integer $b \ge 2$. For $x \in \{0, 1\}^n$ and $1 \le s \le b$, let $D_s^{\mathrm{burst}}(x)$ be the set of strings of
length $n - s$ obtained from $x$ by deleting $s$ **consecutive** bits $x_i, x_{i+1}, \dots, x_{i+s-1}$ for some
$1 \le i \le n - s + 1$.

- A code $C \subseteq \{0, 1\}^n$ corrects a **burst of exactly $b$ deletions** if $D_b^{\mathrm{burst}}(x) \cap D_b^{\mathrm{burst}}(y) = \emptyset$
  for all distinct $x, y \in C$. Let $B_b(n)$ be the largest size of such a code.
- A code $C$ corrects a **burst of at most $b$ deletions** if, for every $1 \le s \le b$, $D_s^{\mathrm{burst}}(x) \cap D_s^{\mathrm{burst}}(y) = \emptyset$
  for all distinct $x, y \in C$ (outputs of different lengths are distinguished by their length). Let $B_{\le b}(n)$ be the
  largest size of such a code.

Define the optimal redundancies $r_b^{\mathrm{exact}}(n) = n - \log_2 B_b(n)$ and $r_{\le b}(n) = n - \log_2 B_{\le b}(n)$.

**Original problem.** Does every fixed $b \ge 3$ admit a constant $c_b$ such that for all $n \ge 2$,
$$r_{\le b}(n) \le \log_2 n + c_b?$$

**Status (2026-12-12).** Yes, by [Ye and Ge, Corollary VI.1](https://arxiv.org/pdf/2610.05696v1)
(October 2026 preprint). Take $q=2$ and $k=b$ in the variable-length burst result. A larger
$c_b$ handles the finitely many small lengths by using a singleton code.

## Background

Burst deletions model synchronization loss in which several consecutive symbols are dropped together, as in
packet-based transmission, racetrack memories and some DNA-storage pipelines. A burst of $b$ deletions is far more
structured than $b$ scattered deletions (see `fixed-t-deletion-code-redundancy`).
The adversarial, linear-fraction regime is the different entry `edit-distance-code-capacity`.

The received length reveals the number of deletions. The difficulty is to protect against all
lengths simultaneously with one code. Earlier constructions paid an extra $O_b(\log\log n)$
bits for this. The fixed-parameter result leaves the dependence on $b$ to be optimized.

**Related questions.**
- Determine the additive constant: find $\lim_{n \to \infty} (r_b^{\mathrm{exact}}(n) - \log_2 n)$, if it exists, for each $b \ge 3$.
- Determine the same quantities for $q$-ary alphabets and for bursts of insertions.

## What is known

- **Bursts of one or two adjacent deletions.** Levenshtein's 1967 code partitions the words into
  $2n$ classes, each correcting bursts of at most two deletions (Wang et al., Eq. (6), Theorem 6).
  Every length-$(n-2)$ output has exactly $2n$ possible inputs for a two-bit burst
  (Lan et al., Theorem III.2). Each class therefore contains exactly one such input per output,
  so it is perfect for exact two-bit bursts. The largest class has size at least $2^n/(2n)$.
  Together with the lower bound below, this gives
  $r_2^{\mathrm{exact}}(n)-\log_2 n\to 1$ and $r_{\le 2}(n)-\log_2 n\to 1$.
- **Exact bursts, $b \ge 3$.** Schoeny, Wachter-Zeh, Gabrys and Yaakobi (2017) achieved redundancy
  $\log_2 n + (b - 1) \log_2 \log_2 n + O_b(1)$ for a burst of exactly $b$ deletions. Sun, Lu, Zhang and Ge subsequently
  removed the $\log\log n$ penalty for exact bursts of every fixed length $b$.
- **Variable-length bursts.** Lenz and Polyanskii (2020) achieved $\log_2 n + O(b^2\log\log n)$ bits.
  Ye and Ge (2026, Theorem VI.1) obtain $\log_2 n + O_{q,b}(1)$ bits even for replacement of
  a substring by one of a different length, with both lengths at most $b$.
- **Lower bound.** Correcting all lengths through $b$ includes exact length $b$. For $n\ge2b$,
  [Schoeny et al., Theorem 4](https://arxiv.org/pdf/1602.06820) gives
  $r_{\le b}(n)\ge r_b^{\mathrm{exact}}(n)\ge b-1+\log_2(n-2b+1)$.
- **Remaining questions.** Determine the limiting additive constants for $b\ge3$ and whether
  $r_{\le b}(n)\le b+\log_2 n+O(1)$ holds with an absolute constant as $b$ grows.

## References

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals," Soviet Physics Doklady, 1966.
- V. I. Levenshtein, "Asymptotically optimum binary code with correction for losses of one or two adjacent bits," Problemy Kibernetiki, 1967 (English translation, Systems Theory Research, 1970).
- S. Wang, Y. Tang, J. Sima, R. Gabrys, and F. Farnoud, [Non-binary codes for correcting a burst of at most t deletions](https://arxiv.org/abs/2210.11818), 2022.
- Z. Lan, Y. Sun, W. Yu, and G. Ge, [Sequence reconstruction under channels with multiple bursts of insertions or deletions](https://arxiv.org/abs/2504.20460v1), 2025.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys, and E. Yaakobi, "Codes correcting a burst of deletions or insertions," IEEE Trans. Inf. Theory, 2017.
- A. Lenz and N. Polyanskii, "Optimal codes correcting a burst of deletions of variable length," Proc. IEEE ISIT, 2020.
- Y. Sun, Z. Lu, Y. Zhang and G. Ge, [Asymptotically Optimal Codes for $(t,s)$-Burst Error](https://arxiv.org/abs/2403.11750), IEEE Trans. Inf. Theory, 2025.
- Z. Ye and G. Ge, [Substring Edit Correcting Codes and Optimal Single Burst-Deletion Correcting Codes](https://arxiv.org/abs/2610.05696v1), preprint, October 2026.
