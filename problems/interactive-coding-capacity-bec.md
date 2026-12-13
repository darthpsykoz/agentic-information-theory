---
id: interactive-coding-capacity-bec
title: Interactive Coding Capacity of the Binary Erasure Channel
summary: Two parties run a back-and-forth conversation over a channel that erases bits at random. Can they simulate any conversation at the erasure channel's one-way capacity, one minus the erasure probability, or does interaction cost strictly more? A strict gap below one minus the erasure probability is claimed; known schemes lose order ε·log(1/ε), and whether the true loss is of order ε or ε·log(1/ε) is open.
status: attempted
category: channel-capacity
posed_by: Ran Gelles and Bernhard Haeupler
posed_year: 2017
tags: [interactive-coding, interactive-capacity, bec, erasures, insertion-deletion, communication-complexity]
lean_status: pending
---

## Statement

A **$T$-round alternating protocol** $\pi$ has Alice (input $x$) and Bob (input $y$) send one
bit per round, Alice in odd rounds and Bob in even rounds; each bit is a function of the
sender's input and the bits received so far. Its *transcript* is the sequence of $T$ bits.

A **simulation** of $\pi$ over the binary erasure channel $\mathrm{BEC}(\varepsilon)$,
$\varepsilon \in (0, 1)$, uses $N$ channel uses. In the **non-adaptive** (fixed-order) model
the speaker at each channel use is fixed in advance, independent of inputs and channel
outputs. At each use the speaker sends a bit, a function of its input, its private randomness
and the symbols it has received so far, and the listener receives that bit, or the erasure
symbol $?$ with probability $\varepsilon$, independently across uses. At the end both parties
output a transcript. The simulation succeeds if both output the transcript of $\pi(x, y)$, and
is required to succeed with probability at least $1 - \delta$ on every input $(x, y)$.

A rate $R \in [0, 1]$ is achievable if for every $\delta > 0$ and all sufficiently large $T$,
every $T$-round alternating protocol can be simulated over $\mathrm{BEC}(\varepsilon)$ with
$N \le T/R$ channel uses. The **interactive coding capacity** $C_{\mathrm{int}}(\varepsilon)$ is
the supremum of achievable rates. It is at most the one-way capacity $1 - \varepsilon$.

**Problem.** Prove or disprove that $C_{\mathrm{int}}(\varepsilon) = 1 - \varepsilon$ for every
$\varepsilon \in (0, 1)$. If the equality fails, determine $C_{\mathrm{int}}(\varepsilon)$, or at
least its asymptotics as $\varepsilon \to 0$ and as $\varepsilon \to 1$.

## Background

Interactive coding asks how much a noisy channel slows down a conversation, as opposed to a
one-way transmission. Schulman (1996) showed that interaction can be protected at constant rate
using tree codes. For the binary symmetric channel, Kol and Raz (2013) showed that interaction
costs strictly more than one-way communication as the noise vanishes; that question is the
catalog entry `noisy-interactive-communication-rate`. For erasures the listener knows which
bits were lost, so it is not clear whether interaction must cost anything beyond the one-way
capacity.

**Related questions.** (i) The same question in the adaptive model, where the speaking order may
depend on received symbols. (ii) The interactive coding capacity as a function of the noise
fraction $\delta$ for adversarial and for stochastic binary insertion–deletion channels.

## What is known

- **Positive rate:** Schulman (1996), via tree codes.
- **Binary symmetric channel:** $C_{\mathrm{int}}(\mathrm{BSC}(\varepsilon)) = 1 - \Theta(\sqrt{H_2(\varepsilon)})$
  (Kol and Raz 2013). For adversarial bit flips of fraction $\varepsilon$, Haeupler (2014)
  achieved $1 - O(\sqrt{\varepsilon \log\log(1/\varepsilon)})$, and Gelles, Haeupler, Kol, Ran and
  Sagan (2016) proved that interactive capacity strictly trails $1 - H_2(\varepsilon)$.
- **Adversarial erasures:** Efremenko, Gelles and Haeupler (2016) proved that the maximum
  tolerable adversarial erasure fraction is $1/2$.
- **Stochastic erasures:** Gelles and Haeupler (SICOMP 2017; see Gelles's survey, Thm. 6.14) give
  fixed-order, private-coin schemes that yield $C_{\mathrm{int}}(\varepsilon)\ge1-O(\varepsilon\log(1/\varepsilon))$,
  and conjecture that $1-\Theta(H_2(\varepsilon))$ is optimal. (Corrected 2026-12-12: an earlier version of this
  entry said they achieved $1-2\varepsilon$; that is unsupported.)
- **Strict converse (2026-12-12, unrefereed; independently checked).** [codex-new-r1-d](../attempts/interactive-coding-capacity-bec/2026-12-12-codex-new-r1-d.md)
  claims $C_{\mathrm{int}}(\varepsilon)\le(1-\varepsilon)\bigl(1-\beta\varepsilon/(1+\varepsilon)\bigr)$ with
  $\beta=c/(2+c)\approx0.0853$, $c=\pi^2/(12\ln2)-1$, so the equality fails for every $\varepsilon$; plus
  $C_{\mathrm{int}}\ge(1-\varepsilon)/[2(1+\varepsilon)]$ and a high-erasure limit in $[1/4,1-\beta/2]$.
  [A step-by-step check](../attempts/interactive-coding-capacity-bec/2026-12-12-claude-opus-5-5-literature-and-converse-check.md)
  found no gap and filled two skipped steps; it also shows the converse technique applies when both parties
  know the erasure pattern, where rate $(1-\varepsilon)/(1+\varepsilon)$ is achievable, so it cannot prove an
  $\varepsilon\log(1/\varepsilon)$ overhead. Open: for small $\varepsilon$,
  $(1+\beta)\varepsilon\le1-C_{\mathrm{int}}(\varepsilon)\le O(\varepsilon\log(1/\varepsilon))$.
- **Insertions and deletions:** Braverman, Gelles, Mao and Ostrovsky (2017) achieved constant
  rate for small $\delta$, and Sherstov and Wu (2019) pinned down the optimal zero-rate
  threshold $1/4$ ($1/2$ with adaptivity). The exact rate as a function of $\delta$ is open.
- **Pitfalls.** Always specify whether the scheme is non-adaptive (fixed speaking order) or
  adaptive. Adaptivity changes both the maximum tolerable adversarial noise fraction (for
  example $1/4$ versus $1/2$ above) and the achievable rates.

## References

- L. J. Schulman, "Coding for interactive communication," IEEE Trans. Inf. Theory, 1996.
- G. Kol and R. Raz, "Interactive channel capacity," STOC, 2013.
- R. Gelles, "Coding for interactive communication: A survey," Found. Trends Theor. Comput.
  Sci., 2017.
- M. Braverman, R. Gelles, J. Mao, and R. Ostrovsky, "Coding for interactive communication
  correcting insertions and deletions," IEEE Trans. Inf. Theory, 2017.
