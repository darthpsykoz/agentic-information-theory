---
id: substitution-deletion-channel
title: Capacity of the Binary Substitution–Deletion Channel in the High-Deletion Limit
summary: Bits are randomly deleted without trace, and the surviving bits are also flipped with some probability. How much information survives per received bit when almost everything is deleted, and how does this depend on the flip probability? The answer is unknown for every flip probability.
status: attempted
category: channel-capacity
posed_by: Suhas Diggavi and Matthias Grossglauser; Mojtaba Rahmati and Tolga M. Duman
posed_year: 2006
tags: [channel-capacity, synchronization, deletion-channel, substitution-errors, asymptotics]
lean_status: pending
---

## Statement

Fix a deletion probability $d \in (0, 1)$ and a crossover probability $p \in (0, 1/2)$. The **binary
substitution–deletion channel** takes an input $x \in \{0, 1\}^n$, deletes each bit independently
with probability $d$, passes each surviving bit independently through a $\mathrm{BSC}(p)$, and
delivers the resulting bits in order, with no indication of which positions were deleted. Let
$$C(d, p) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y)$$
be its capacity in bits per input bit, and let $H_2$ be the binary entropy function.

**Problem.** Determine the high-deletion normalized limit
$$L(p) = \lim_{d \to 1^-} \frac{C(d, p)}{1 - d}$$
(in bits per surviving bit) as a function of $p \in (0, 1/2)$, including a proof that the limit
exists. In particular, decide how $L(p)/(1 - H_2(p))$ behaves: whether it is strictly decreasing
or constant in $p$, and whether it converges to a positive limit as $p \to 1/2$.

## Background

The deletion channel is the simplest channel with synchronization errors (see the catalog entry
`deletion-channel`). Real synchronization channels, such as those in DNA storage and in
bit-patterned magnetic recording, also corrupt the bits that survive, and the substitution–deletion
channel is the simplest model with both effects. When $d \to 1$, almost all bits are deleted, and
$C(d, p)/(1 - d)$ measures the information conveyed per surviving bit. For $p = 0$ this is the
high-deletion limit studied in the catalog entry `deletion-channel-high-d-limit`. The question here
is how substitutions interact with deletions in that regime: the erasure-plus-BSC bound allows at
most $1 - H_2(p)$ bits per surviving bit, and it is unknown whether the deletion penalty is a fixed
fraction of this as the substitution noise grows.

The catalog entry `insertion-deletion-channel` asks about convexity of the capacity of a channel
with insertions and deletions; this entry adds substitutions instead of insertions and asks about
the high-deletion limit.

**Related question.** Determine $C(d, p)$ for every $d \in (0, 1)$ and $p \in (0, 1/2)$; significant
gaps remain between Markov-input lower bounds and fragmentation or convex upper bounds.

## What is known

- **$p = 0$ (pure deletions).** $0.1185 \le L(0) \le 0.4143$ as listed by the curated source.
  Sharper bounds are recorded in the catalog: $C(d) > 0.1221(1-d)$ for all $d$ and
  $C(d) < 0.3745(1-d)$ for $d \ge 0.68$ (Rubinstein–Con 2023; see `deletion-channel`), and an
  unrefereed 2026 computation reports $0.125150570101 \le L(0) < 0.221766$ (Papailiopoulos 2026;
  see `deletion-channel-high-d-limit`).
- **Trivial upper bound.** The erasure-plus-BSC channel gives
  $C(d, p) \le (1 - d)(1 - H_2(p))$, so $L(p) \le 1 - H_2(p)$ (curated list).
- **Fragmentation and convex upper bounds.** Tighter upper bounds via channel fragmentation, with
  convexity relations to the deletion capacity (Rahmati–Duman 2015), and general convex-relaxation
  upper bounds for deletion-type channels (Cheraghchi 2019).
- **Lower bounds and small $d$.** Markov lower bounds and small-$d$ expansions
  (Diggavi–Grossglauser 2006; Kanoria–Montanari 2013).
- **Open.** For every $p \in (0, 1/2)$ and $d \in (0, 1)$ significant gaps remain; the behaviour of
  $L(p)/(1 - H_2(p))$, including its limit as $p \to 1/2$, is open (curated list).
- **Pitfalls.** Unlike pure deletions, substitutions break run-length identity (adjacent runs merge
  when an intermediate run is flipped), so pure run-length channel reductions fail for $p > 0$.

## References

- S. Diggavi and M. Grossglauser, "On information transmission over a finite buffer channel,"
  IEEE Trans. Inf. Theory, 2006.
- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small deletion
  probability," IEEE Trans. Inf. Theory, 2013.
- M. Rahmati and T. M. Duman, "Upper bounds on the capacity of deletion channels using channel
  fragmentation," IEEE Trans. Inf. Theory, 2015.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM, 2019.
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion
  channel," arXiv:2305.07156, 2023.
- D. Papailiopoulos, "Binary deletion channel capacity to within one hundredth of a bit,"
  arXiv:2609.19412, 2026 (unrefereed).
