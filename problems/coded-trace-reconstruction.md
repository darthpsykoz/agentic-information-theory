---
id: coded-trace-reconstruction
title: Number of Traces Needed for High-Rate Coded Binary Trace Reconstruction
summary: A binary codeword is read several times through a channel that randomly deletes bits. How many such noisy copies suffice to recover every codeword of a code of rate close to one? The best binary codes need far more copies than the known lower bound, an exponential gap.
status: attempted
category: coding-theory
posed_by: Cheraghchi, Gabrys, Milenkovic and Ribeiro; Brakensiek, Li and Spang
posed_year: 2020
tags: [trace-reconstruction, deletion-channel, coded-trace-reconstruction, synchronization, dna-storage]
lean_status: pending
---

## Statement

Fix a deletion probability $p\in(0,1)$. A **trace** of $x\in\{0,1\}^n$ is the output of the binary
deletion channel $\mathrm{BDC}(p)$ on input $x$: each bit is deleted independently with probability
$p$ and the surviving bits are concatenated. A code $\mathcal{C}\subseteq\{0,1\}^n$ is
**$T$-trace reconstructible** if there is a decoder that, for every $x\in\mathcal{C}$, recovers $x$ from
$T$ independent traces of $x$ with probability $1-o(1)$ as $n\to\infty$.

For $\varepsilon\in(0,1)$ let $T^*(p,\varepsilon)$ be the least $T$ such that, for all sufficiently large
$n$, there is a $T$-trace reconstructible code $\mathcal{C}\subseteq\{0,1\}^n$ of rate
$\frac1n\log_2|\mathcal{C}|\ge 1-\varepsilon$.

**Problem.** Determine the growth of $T^*(p,\varepsilon)$ as $\varepsilon\to0$. The central open
question is: **prove or disprove that $T^*(p,\varepsilon) = \mathrm{poly}(\log(1/\varepsilon))$** for every
fixed $p\in(0,1)$. Known bounds are $\tilde\Omega(\log^{5/2}(1/\varepsilon))$ and
$\exp\big(O_p(\log^{1/3}(1/\varepsilon))\big)$.

## Background

Trace reconstruction asks how many independent deletion-channel outputs are needed to recover an
unknown string. It is a model for DNA data storage, where each stored strand is read many times with
synchronization errors. In the uncoded problem the string is arbitrary or uniformly random; see the
catalog entries `trace-reconstruction-worst-case` and `trace-reconstruction-average-case`. In the coded
problem the writer chooses the strings, which can reduce the number of traces needed dramatically.

Brakensiek, Li and Spang (2020) reduced coded trace reconstruction to average-case trace reconstruction
on short blocks. They obtained binary codes of rate $1-\varepsilon$ that need a number of traces
independent of $n$. Over large alphabets the right answer is $\Theta(\log(1/\varepsilon))$. For binary
codes there is an exponential gap between the bounds.

**Related questions.** (a) The minimum redundancy $r^*(n,T,p) = n-\log_2|\mathcal{C}|$ of a $T$-trace
reconstructible binary code when $T = \Omega(\log n)$ grows with $n$ (Cheraghchi, Gabrys, Milenkovic and
Ribeiro 2020). (b) The exact $T$-trace binary deletion capacity for fixed $T=2,3$ (source entry).
(c) **2D matrix trace reconstruction.** In an $n\times n$ binary matrix, each row and each column is
independently deleted with probability $p$. Determine the optimal number of traces $T_{2\mathrm{D}}(n,p)$
for worst-case and average-case reconstruction. Worst case: $\exp(\tilde O(\sqrt n))$ traces suffice
(Krishnamurthy, Mazumdar, McGregor and Pal 2021) and lower bounds are polynomial. Closing the gap
between $\exp(\tilde O(\sqrt n))$ and $\mathrm{poly}(n)$ is open (source entry).

## What is known

- **Binary coded trace reconstruction.** Brakensiek, Li and Spang (2020) gave a black-box reduction to
  average-case trace reconstruction and constructed rate-$(1-\varepsilon)$ binary codes recoverable from
  $T = \exp\big(O_p(\log^{1/3}(1/\varepsilon))\big)$ traces, independent of $n$. The lower bound is
  $T = \tilde\Omega(\log^{5/2}(1/\varepsilon))$ (source entry).
- **Large alphabets.** Over alphabets of size $O_\varepsilon(1)$, $T = \Theta(\log(1/\varepsilon))$ is tight
  (Brakensiek, Li and Spang 2020, per source entry).
- **Growing number of traces.** Cheraghchi, Gabrys, Milenkovic and Ribeiro (2020) analyzed coded trace
  reconstruction with sublinear redundancy when $T$ grows with $n$.
- **Uncoded worst case, for comparison.** Chase (2021) proved the published upper bound
  $\exp(O(n^{1/5}\log^5 n))$ against a lower bound $\tilde\Omega(n^{3/2})$. Status note: an unrefereed 2026
  `openai/math` Family 122 manuscript claims an $n^{\Omega(\log\log n)}$ lower bound and a quasipolynomial
  upper bound for uncoded worst-case trace reconstruction, pending peer review (source entry).
- **2D worst case.** $\exp(\tilde O(\sqrt n))$ traces suffice for $n\times n$ matrices (Krishnamurthy,
  Mazumdar, McGregor and Pal 2021); lower bounds remain polynomial.
- **Upper bound via Rubinstein (2026-12-12 note, unverified).** Combining Brakensiek–Li–Spang with Rubinstein (ICALP 2023) is sketched to give $T^*\le\exp(\tilde O(\log^{1/5}(1/\varepsilon)))$, improving the $\log^{1/3}$ exponent above, but the combination is unchecked: BLS need failure probability $\sim N^{-900}$ while Rubinstein proves $O(1/n)$, and BLS's repeat-and-majority remark does not by itself justify that failure rate (explicit counterexample in the attempt below).
- **Conditional answer and converse (2026-12-12, unrefereed).** [codex-new-r1-c](../attempts/coded-trace-reconstruction/2026-12-12-codex-new-r1-c.md) shows that the September 2026 worst-case lower bound above (unrefereed) rules out polylogarithmically many traces for every fixed $p$, and gives a quasipolynomial upper bound in $\log(1/\varepsilon)$ via a coarse alignment. [This attempt](../attempts/coded-trace-reconstruction/2026-12-12-claude-opus-5-5-two-point-converse.md) proves an unconditional two-point strong converse $T^*(p,\varepsilon)\ge\max_k\ln(1/(2\ln2\,k2^k\varepsilon))/(2\ln(1/\rho_k))$ ($\rho_k$ the largest single-trace Bhattacharyya coefficient of two length-$k$ inputs), recovering the erasure floor with an explicit constant at $k=1$ and $\tilde\Omega(\log^{5/2}(1/\varepsilon))$ via Chase's estimate (finite core in `InfoTheory.PaperProofs.CodedTraceTwoPoint`). The central question is essentially whether worst-case trace reconstruction at length $\approx\log(1/\varepsilon)$ needs only polynomially many traces.
- **Pitfall (simultaneous-erasure floor).** Each bit is deleted in all $T$ traces with probability
  $p^T>0$, so any rate-$(1-\varepsilon)$ code needs $p^T\lesssim\varepsilon$. This forces
  $T=\Omega_p(\log(1/\varepsilon))$. In particular, sublinear redundancy $r=o(n)$ is impossible for fixed
  $T=O(1)$ at constant $p>0$, and requires $T=\omega(1)$ growing with $n$ (source entry).

## References

- J. Brakensiek, R. Li, and B. Spang, "Coded trace reconstruction in a constant number of traces,"
  FOCS, 2020.
- M. Cheraghchi, R. Gabrys, O. Milenkovic, and J. Ribeiro, "Coded trace reconstruction," IEEE Trans.
  Inf. Theory, 2020.
- A. Krishnamurthy, A. Mazumdar, A. McGregor, and S. Pal, "Trace reconstruction: Generalized and
  parameterized," IEEE Trans. Inf. Theory, 2021.
- Z. Chase, "Separating words and trace reconstruction," STOC, 2021.
