---
id: qary-deletion-channel
title: Capacity and High-Deletion Limit of the q-ary Deletion Channel
summary: Symbols from an alphabet of size q, such as the four DNA bases, are randomly deleted without trace. How much information survives per received symbol when almost everything is deleted? The exact constant is unknown for every q of at least 3, as is the capacity itself.
status: attempted
category: channel-capacity
posed_by: folklore since Dobrushin
posed_year: 1967
tags: [channel-capacity, synchronization, deletion-channel, dna-storage]
lean_status: pending
---

## Statement

Fix an integer $q \ge 3$ and a deletion probability $d \in (0, 1)$. The **$q$-ary deletion channel**
takes an input string $x \in \mathcal{X}^n$, $\mathcal{X} = \{0, 1, \dots, q-1\}$, deletes each symbol
independently with probability $d$, and delivers the surviving symbols in order, **with no indication
of which positions were deleted**. By Dobrushin's (1967) coding theorem for synchronization channels,
its capacity
$$C_q(d) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y)$$
exists (in bits per input symbol). The erasure channel bound gives $C_q(d) \le (1-d)\log_2 q$.

**Problem.** Determine the high-deletion limit
$$L(q) = \lim_{d \to 1^-} \frac{C_q(d)}{1 - d}$$
(in bits per surviving symbol) as a function of $q$: show that the limit exists and find its value for
some $q \ge 3$, notably $q = 4$. Matching upper and lower bounds, or a computable characterization,
would count as an answer.

## Background

The binary deletion channel is the canonical open synchronization channel (catalog entries
`deletion-channel` and, for its high-deletion limit, `deletion-channel-high-d-limit`). Larger
alphabets matter in practice: DNA storage uses $q = 4$, and symbol-level deletions occur in
sequencing. For large $q$, a deletion pattern is easier to infer, yet loss of synchronization still
costs rate. The high-deletion regime $d \to 1$ isolates this cost: the receiver sees a sparse random
subsequence, and $L(q)$ measures how much each surviving symbol can carry.

**Related questions.**
- Determine $C_q(d)$ exactly, or by matching bounds, at any $q \ge 3$ and $d \in (0, 1)$.
- Determine the second-order behavior of $\log_2 q - L(q)$ as $q \to \infty$.

## What is known

- **Binary case.** For $q = 2$, classical bounds gave $0.1185 \le L(2) \le 0.4143$
  (Mitzenmacher–Drinea 2006; Dalai 2011; Rahmati–Duman 2015). Rubinstein–Con (2023) refined the
  upper bound to $L(2) \le 0.3745$. Unrefereed September–November 2026 preprints claim
  $L(2) \le 0.25$ (Soysal 2026, arXiv:2609.13351), tight $0.01$-bit global bounds (Papailiopoulos
  2026, arXiv:2609.19412), and improved high-deletion lower bounds via channel composition
  (Aghajan–Duman 2026, arXiv:2611.36585).
- **Trivial bound.** For every $q$, $C_q(d) \le (1-d)\log_2 q$, so $L(q) \le \log_2 q$ (erasure
  channel comparison; see Cheraghchi–Ribeiro 2021).
- **Non-binary bounds.** Rahmati and Duman (2013, arXiv:1301.6599; 2015) derived upper bounds for
  $q$-ary deletion channels; combined with Dalai's binary bound this gives $L(q)\le\log_2q-1+L(2)$.
  (A 2026-12-12 check found no $q$-ary bounds in the arXiv full text of Cheraghchi 2019, previously
  cited here.) Tavakoli, Nguyen and Bose
  (2026, arXiv:2607.19559, preprint) derived combinatorial capacity bounds.
- **Large $q$.** Large-alphabet marker and run-length codes show that $L(q) = \Omega(\log q)$, with a
  non-vanishing synchronization penalty below $\log_2 q$ (as summarized in the curated source list).
- **Large-$q$ expansion and explicit brackets (2026-12-12, unrefereed).** [codex-scheduled](../attempts/qary-deletion-channel/2026-12-12-codex-scheduled.md)
  shows that $L(q)$ exists and is computable in principle, and claims
  $L(q)=\log_2q-\log_2\ln q-(2\log_2e-1)+o(1)$. [A line-by-line check](../attempts/qary-deletion-channel/2026-12-12-claude-opus-5-5-effective-bounds.md)
  found no gap (one harmless sign slip) and, by freeing the converse's parameters, gives explicit upper
  bounds beating $\log_2q-1+L(2)$ for every $q=2^e$, $5\le e\le512$ tested (floating point with margins), e.g.
  $25.920\le L(2^{32})\le26.101$, $56.803\le L(2^{64})\le56.825$. The bound is useless for $q\le16$; $L(4)$
  remains in $[0.139,1.4143]$.
- **Gap.** For fixed small $q \ge 3$, especially $q = 4$, large gaps remain between Markov and
  run-length lower bounds and convex or combinatorial upper bounds at every $d \in (0, 1)$. The
  exact value of $L(q)$ is open for every $q \ge 3$.
- **Pitfalls.** Do not equate the deletion capacity with the $q$-ary erasure capacity
  $(1-d)\log_2 q$. Even as $q \to \infty$, synchronization loss imposes a strict non-vanishing
  penalty below $(1-d)\log_2 q$ at fixed $d$.

## References

- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," Probl. Inf. Transm., 1967.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," Proc. IEEE ISIT, 2011.
- M. Rahmati and T. M. Duman, "An upper bound on the capacity of non-binary deletion channels," arXiv:1301.6599, 2013.
- M. Rahmati and T. M. Duman, "Upper bounds on the capacity of deletion channels using channel fragmentation," IEEE Trans. Inf. Theory, 2015.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM, 2019.
- M. Cheraghchi and J. Ribeiro, "An overview of capacity results for synchronization channels," IEEE Trans. Inf. Theory, 2021.
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," arXiv:2305.07156, 2023.
- Tavakoli, Nguyen and Bose, "Combinatorial capacity bounds for the q-ary deletion channel," arXiv:2607.19559, 2026.
- Ö. Soysal, "A new upper bound on the binary deletion channel capacity," arXiv:2609.13351, 2026.
- Papailiopoulos, arXiv:2609.19412, 2026.
- Aghajan and Duman, "Lower bounds on deletion channel capacity in the high-deletion regime via channel composition," arXiv:2611.36585, 2026.
