---
id: burst-deletion-code-redundancy
title: Optimal Redundancy of Codes Correcting a Burst of at Most b Deletions
summary: Binary codes that correct one burst of up to b consecutive deleted bits need about log n redundant bits. The best constructions pay an extra term of order log log n. Can that term be removed, so that log n plus a constant depending only on b suffices?
status: open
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

**Problem.** Prove or disprove: for every fixed $b \ge 3$ there is a constant $c_b$ such that, for all $n \ge 2$,
$$r_{\le b}(n) \le \log_2 n + c_b.$$
Equivalently, decide whether the secondary $\Theta(\log \log n)$ term in the best known constructions for variable-length
bursts can be removed. Since every such code corrects a single deletion, $r_{\le b}(n) \ge \log_2 n - O(1)$, so a positive
answer would determine $r_{\le b}(n)$ up to an additive $O_b(1)$.

## Background

Burst deletions model synchronization loss in which several consecutive symbols are dropped together, as in
packet-based transmission, racetrack memories and some DNA-storage pipelines. A burst of $b$ deletions is far more
structured than $b$ scattered deletions: scattered deletions need about $2t \log_2 n$ redundancy for fixed $t$ (see the
catalog entry `fixed-t-deletion-code-redundancy`), whereas a single burst needs only about $\log_2 n$, the cost of
locating it. The adversarial, linear-fraction regime is the different entry `edit-distance-code-capacity`.

For bursts of exactly $b$ deletions, the redundancy has been pinned down to $\log_2 n + O_b(1)$. When the burst length is
unknown but at most $b$, the decoder must also determine the length, and the best constructions pay an additional
$O(\log \log n)$ bits. Whether this penalty is intrinsic is the question here.

**Related questions.**
- Determine the additive constant: find $\lim_{n \to \infty} (r_b^{\mathrm{exact}}(n) - \log_2 n)$, if it exists, for each $b \ge 2$.
- Determine the same quantities for $q$-ary alphabets and for bursts of insertions.

## What is known

- **Bursts of one or two adjacent deletions.** Levenshtein (1970) constructed asymptotically optimal codes correcting
  the loss of one or two adjacent bits, with redundancy $\log_2 n + O(1)$, matching the sphere-packing lower bound
  $\log_2 n + \Omega_b(1)$ (source entry). The source states this result as $r_2^{\mathrm{exact}}(n) = \log_2 n + O(1)$; by the
  paper's title, it covers a burst of at most two deletions, which is why the Statement asks about $b \ge 3$.
- **Exact bursts, $b \ge 3$.** Schoeny, Wachter-Zeh, Gabrys and Yaakobi (2017) achieved redundancy
  $\log_2 n + (b - 1) \log_2 \log_2 n + O_b(1)$ for a burst of exactly $b$ deletions. Sun, Lu, Zhang and Ge subsequently
  removed the $\log \log n$ penalty, achieving $\log_2 n + O_b(1)$ for exact bursts of every fixed length $b$ (source entry;
  no year or venue given there).
- **Variable-length bursts.** For a burst of at most $b$ deletions, Lenz and Polyanskii (2020) achieved
  $\log_2 n + O(b^2 \log \log n)$; subsequent work narrowed the coefficient of the $\log \log n$ term (source entry). Removing the
  term entirely is open.
- **Lower bound.** A code correcting a burst of at most $b$ deletions corrects a single deletion, so its redundancy is at least
  that of single-deletion codes, $\log_2 n - O(1)$ (Levenshtein 1966).
- **Open.** Whether $r_{\le b}(n) = \log_2 n + O_b(1)$ for $b \ge 3$, and the exact additive $O_b(1)$ term for exact bursts
  (source entry).
- **Pitfalls.** Exact bursts of fixed length $b$ are solved up to $\log_2 n + O_b(1)$; the open $\log \log n$ gap concerns
  variable-length bursts of at most $b$ deletions, plus the exact constant term (source entry).

## References

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals," Soviet Physics Doklady, 1966.
- V. I. Levenshtein, "Asymptotically optimum binary code with correction for losses of one or two adjacent bits," Systems Theory Research, 1970.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys, and E. Yaakobi, "Codes correcting a burst of deletions or insertions," IEEE Trans. Inf. Theory, 2017.
- A. Lenz and N. Polyanskii, "Optimal codes correcting a burst of deletions of variable length," Proc. IEEE ISIT, 2020.
