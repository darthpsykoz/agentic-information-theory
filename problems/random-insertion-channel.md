---
id: random-insertion-channel
title: Capacity of the Binary Random Insertion Channel
summary: Random bits are slipped into a transmitted bit stream at unknown positions, while every sent bit still arrives in order. What is the maximum reliable data rate? No exact value is known for any insertion probability, and the gaps between upper and lower bounds remain wide.
status: attempted
category: channel-capacity
posed_by: folklore since Dobrushin
posed_year: 1967
tags: [channel-capacity, synchronization, insertion-channel]
lean_status: pending
---

## Statement

Fix $p \in (0, 1)$. The **binary (Bernoulli) random insertion channel** $\mathsf{Ins}(p)$ maps an input
string $x = (x_1, \dots, x_n) \in \{0, 1\}^n$ to an output string $Y$ as follows. Independently for each
$j$, with probability $1 - p$ the bit $x_j$ is emitted alone, and with probability $p$ the pair
$(x_j, U_j)$ is emitted, where $U_j$ is an independent uniform random bit. The output $Y$ is the
concatenation of the emitted blocks, **with no indication of which output bits were inserted**.
So every transmitted bit survives, in order, as a subsequence of $Y$, and $n \le |Y| \le 2n$.
(Inserting $U_j$ before rather than after $x_j$ gives the same capacity, by reversing all strings.)

By Dobrushin's (1967) coding theorem for channels with synchronization errors, the Shannon capacity
$$C_{\mathrm{ins}}(p) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y)$$
exists (in bits per input bit).

**Problem.** Determine $C_{\mathrm{ins}}(p)$ for some $p \in (0, 1)$. A closed form, a single-letter or
otherwise computable characterization, or matching upper and lower bounds at any interior $p$ would
count as an answer.

## Background

Insertion channels are the companions of the deletion channel among synchronization channels. They
model timing errors in which the receiver's clock runs fast and samples spurious symbols, and they
appear in models of DNA storage and of racetrack and bit-patterned media. Unlike the deletion
channel, no transmitted information is erased: the input is a subsequence of the output. The
difficulty is that the receiver does not know which output positions are genuine, and this loss of
synchronization destroys the single-letter structure that makes memoryless channels tractable.

The problem complements several catalog entries. See `deletion-channel` (pure deletions),
`insertion-deletion-channel` (Gallager's model, in which a bit is *replaced* by two uniform bits, so
the original bit is lost), and `binary-duplication-channel` (insertions that copy the adjacent input
bit, the sticky channel). Here the inserted bits are uniform and independent of the input, and the
original bit always survives.

**Related questions.**
- *Small-$p$ expansion.* Determine the exact coefficients of $p\log(1/p)$ and of $p$ in
  $1 - C_{\mathrm{ins}}(p)$ as $p \to 0$, the analogue of the Kalai–Mitzenmacher–Sudan and
  Kanoria–Montanari expansions for deletions (see `deletion-channel-small-d-asymptotics`).
- *Geometric insertions.* In the geometric model, a $\mathrm{Geom}$-distributed number $N_j$ of
  i.i.d. uniform bits, $\Pr[N_j = k] = (1-p)p^k$ for $k \ge 0$, is inserted in each gap. Determine
  its capacity and its scaling as $p \to 1$.

## What is known

- **Coding theorem.** The capacity exists and equals the limit of normalized multi-letter mutual
  informations (Dobrushin 1967).
- **Lower bounds.** Achievable rates come from evaluating i.u.d. inputs and finite-order Markov
  inputs (Davey–MacKay 2001; Mitzenmacher 2009; Mercier et al. 2010).
- **Upper bounds.** Upper bounds come from genie-aided revelation of boundaries or run lengths, from
  channel fragmentation (Rahmati–Duman 2015), and from convex-programming bounds (Cheraghchi 2019).
  A survey of these methods is Cheraghchi–Ribeiro (2021).
- **Gap.** No exact closed-form capacity is known for any $p \in (0, 1)$. Substantial gaps remain
  between Markov lower bounds and genie or convex upper bounds, for instance at $p = 0.5$ in the
  Bernoulli model (as summarized in the curated source list).
- **Small $p$.** Tegin and Duman study insertion channels with small insertion probabilities
  (Tegin–Duman 2025, arXiv:2504.14035). Their companion paper arXiv:2411.14771 carries the
  Kanoria–Montanari method over to two binary insertion channels, including Gallager's model, and
  determines the capacity to first order in the insertion probability (as recorded in the catalog
  entry `deletion-channel-small-d-asymptotics`). The exact coefficient of $p\log(1/p)$ versus $p$
  in $1 - C_{\mathrm{ins}}(p)$ is less sharply settled than its deletion analogue.
- **Pitfalls.** State precisely whether insertions are *Bernoulli* (at most one random bit per input
  symbol) or *geometric* (possibly several random bits per gap), and whether inserted bits are
  *uniform random* or *duplications* of adjacent input bits (the sticky channel of
  `binary-duplication-channel`). These models have different capacities.

## References

- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," Probl. Inf. Transm., 1967.
- M. Mitzenmacher, "A survey of results for deletion channels and related synchronization channels," Probab. Surv., 2009.
- M. Rahmati and T. M. Duman, "Upper bounds on the capacity of deletion channels using channel fragmentation," IEEE Trans. Inf. Theory, 2015.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM, 2019.
- M. Cheraghchi and J. Ribeiro, "An overview of capacity results for synchronization channels," IEEE Trans. Inf. Theory, 2021.
- B. Tegin and T. M. Duman, "On the capacity of insertion channels for small insertion probabilities," arXiv:2504.14035, 2025.
- B. Tegin and T. M. Duman, "Capacity approximations for insertion channels with small insertion probabilities," arXiv:2411.14771 (v4, Dec 2025).
