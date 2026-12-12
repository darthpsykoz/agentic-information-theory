---
id: single-duplication-sticky-channel
title: Capacity of the Single-Duplication Binary Sticky Channel
summary: Each transmitted bit is independently either sent once or doubled. Runs never disappear, so the capacity is a one-dimensional optimization over run lengths. Still, no closed form is known, and nobody has proved that the best run-length distribution uses only finitely many lengths.
status: attempted
category: channel-capacity
posed_by: Michael Mitzenmacher
posed_year: 2008
tags: [channel-capacity, synchronization, duplication-channel, sticky-channel, discrete-input]
lean_status: pending
---

## Statement

Fix $p \in (0, 1)$. In the **Bernoulli-1 binary duplication (sticky) channel**, each input bit
$x_i \in \{0, 1\}$ is independently output once, as $x_i$, with probability $1 - p$, or twice, as
$x_i x_i$, with probability $p$; the outputs are concatenated. Equivalently, an input run of length
$\ell \ge 1$ becomes an output run of length $\ell + \mathrm{Bin}(\ell, p)$, and the sequence of
alternating runs is preserved. Writing $L$ for an input run length and
$S = L + \mathrm{Bin}(L, p)$ for the corresponding output run length, the capacity in bits per input
bit is
$$C_{\mathrm{dup},1}(p) = \sup_{P_L} \frac{I(L; S)}{\mathbb{E}[L]},$$
the supremum over distributions $P_L$ on $\mathbb{Z}_{\ge 1}$ with $\mathbb{E}[L] < \infty$
(Mitzenmacher 2008; Mercier–Bhargava–Tarokh 2010).

**Problem.** Prove or disprove: for every $p \in (0, 1)$ the supremum is attained by a run-length
distribution $P_L^\star$ with **finite support**. Mitzenmacher (2008) conjectured finite input
support.

## Background

Sticky channels, in which symbols may be repeated but never deleted, are the cleanest
synchronization channels: because no run ever disappears, the channel acts independently on input
run lengths, and the capacity reduces to the single-letter fractional optimization above. Even so,
neither the capacity nor the shape of the optimal run-length distribution is known.

The catalog entry `binary-duplication-channel` studies the *geometric* duplication channel, where
each bit is repeated a geometric number of times and a run of length $r$ becomes a negative-binomial
number of output bits. Here each bit is duplicated at most once. That entry's "What is known" also
records recent results on other sticky-channel families.

**Related question.** Determine $C_{\mathrm{dup},1}(p)$ in closed form for $p \in (0, 1)$.

## What is known

- **Single-letter reduction.** The channel reduces to an i.i.d.-run-length memoryless channel with
  input $L \in \mathbb{Z}_{\ge 1}$ and output $L + \mathrm{Bin}(L, p)$, under the average run-length
  normalization $\max_{P_L} I(L; L + \mathrm{Bin}(L, p))/\mathbb{E}[L]$ (Mitzenmacher 2008;
  Mercier–Bhargava–Tarokh 2010).
- **Numerics and conjecture.** Mitzenmacher (2008) computed numerical Blahut–Arimoto bounds and
  conjectured finite input support.
- **Survey.** Capacity results for synchronization channels are surveyed in Cheraghchi–Ribeiro
  (2021).
- **Open.** Neither a closed form for $C_{\mathrm{dup},1}(p)$ nor a proof of finite support of the
  optimal run-length distribution for all $p \in (0, 1)$ is known (curated list).
- **Pitfalls.** Because of the denominator $\mathbb{E}[L]$ (bits per input channel use, not per
  run), maximizing $I(L; S)/\mathbb{E}[L]$ is a fractional concave program, handled via Dinkelbach's
  parametric form $\max_{P_L} [I(L; S) - \lambda \mathbb{E}[L]]$, not an ordinary fixed-cost
  maximization.

## References

- M. Mitzenmacher, "Capacity bounds for sticky channels," IEEE Trans. Inf. Theory, 2008.
- H. Mercier, V. K. Bhargava, and V. Tarokh, "A survey of error-correcting codes for channels with
  symbol synchronization errors," IEEE Commun. Surveys Tuts., 2010.
- M. Cheraghchi and J. Ribeiro, "An overview of capacity results for synchronization channels,"
  IEEE Trans. Inf. Theory, 2021.
