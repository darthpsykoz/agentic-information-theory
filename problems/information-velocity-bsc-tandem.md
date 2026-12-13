---
id: information-velocity-bsc-tandem
title: Information Velocity of a Tandem of Binary Symmetric Channels
summary: One bit must be relayed along a very long chain of noisy binary links, each node forwarding what it has heard so far. How many hops per time step can the information advance while staying reliable? A positive speed is known to exist, but its exact value is unknown.
status: attempted
category: network-info-theory
posed_by: Rajagopalan and Schulman; Ling and Scarlett
posed_year: 1994
tags: [information-velocity, line-network, relaying, tandem-channels, binary-symmetric-channel, tree-codes]
lean_status: pending
---

## Statement

Fix $p \in (0, 1/2)$ and a number of hops $k$. Nodes $0, 1, \dots, k$ form a chain. For each
$i\in\{0,\dots,k-1\}$, the link from node $i$ to node $i+1$ is an independent copy of
$\mathrm{BSC}(p)$, used once per time step. There is no feedback. Node $0$ holds a message
$M \in \{0,1\}^m$, uniform. At each time $t = 1, \dots, T$:

- node $0$ sends $X_{0,t} = f_{0,t}(M)$;
- each intermediate node $i \in \{1,\dots,k-1\}$ sends $X_{i,t} = f_{i,t}(Y_{i,1}^{t-1})$, a function of
  the symbols it has received so far;
- node $i+1$ receives $Y_{i+1,t} = X_{i,t} \oplus N_{i,t}$, where the $N_{i,t}$ are i.i.d.
  Bernoulli$(p)$.

After time $T$, node $k$ outputs an estimate $\hat M = g(Y_{k,1}^T)$. A velocity $v>0$ is
**achievable** for $m$-bit messages if there are schemes with $T = T(k) \le \lceil k/v\rceil$ and
$\Pr[\hat M \neq M] \to 0$ as $k \to \infty$. The **information velocity** $v_m(W)$ of the channel
$W$ is the supremum of achievable velocities.

**Problem.** Determine $v_1(\mathrm{BSC}(p))$ exactly for $p \in (0, 1/2)$. Weaker but still open
targets are its asymptotics as $p\to0$ and as $p\to1/2$. For instance, as $p\to0$, does
$1 - v_1(\mathrm{BSC}(p))$ scale as $O(\sqrt p)$ or as $\Theta(p\log(1/p))$?

*Catalog note (2026-12-12):* per the 2026-12-12 attempts, these scaling questions are already settled by Ling and Scarlett (IEEE T-IT 2022, Theorems 2–3): $1-v_1=\Theta(p)$ as $p\to0$ (neither of the two options above) and $v_1=\Theta(\delta^2)$ as $p=\tfrac12-\tfrac\delta2\to\tfrac12$. The open targets are the exact value and the sharp constants. See "What is known".

## Background

Classical multi-hop capacity fixes the number of hops and lets the blocklength grow. Decode-and-forward
then gives rate $1 - H_2(p)$ for any fixed chain of $\mathrm{BSC}(p)$ links. Information velocity asks
a different question: how fast information can travel along a chain whose length goes to infinity,
with the time budget $T = k/v$ growing at the same rate. Standard block decode-and-forward pays a
delay at every hop, so good schemes pipeline: each node starts forwarding before it is sure of the
message.

Rajagopalan and Schulman (1994) showed, using tree codes, that positive velocity is possible over any
nontrivial noisy channel. The question was formulated sharply and studied systematically by Ling and
Scarlett. For erasure channels the single-bit problem is trivial. For the BSC, even for one bit, the
best upper and lower bounds remain far apart. The question is related to streaming, delay-limited
communication, and noisy distributed computation. See also the catalog entry `gaussian-line-relay-network`
for line networks in the usual fixed-hop capacity sense.

**Related questions.** (a) The multi-bit velocity $v_m(\mathrm{BEC}(\varepsilon))$ when
$m = \Omega(\sqrt{k})$ (in particular $m = \Theta(k)$) without global causal state information
(Chen and Wang 2026). (b) Multi-bit velocity $v_m(\mathrm{BSC}(p))$ with $m$ growing with $k$.
(c) Cascaded AWGN channels with feedback (Domanovitz, Khina, Philosof and Kochman, arXiv:2311.14223).

## What is known

- **Positivity.** $v_1(W) > 0$ for every nontrivial channel, via tree-code pipelining over noisy chains
  (Rajagopalan and Schulman 1994).
- **Erasure channels.** $v_1(\mathrm{BEC}(\varepsilon)) = 1-\varepsilon$, trivially: each node forwards
  the bit as soon as it receives it (source entry). Chen and Wang (2026, arXiv:2604.13588) showed $v_m(\mathrm{BEC}(\varepsilon)) = 1-\varepsilon$ for all $m = o(k^{1/2})$, and for
  $m = o(k)$ with global causal state information.
- **BSC bounds.** Ling and Scarlett (2022–2023; arXiv:2112.07120, arXiv:2208.02003, arXiv:2304.02226)
  proved nontrivial upper bounds (via max-flow, percolation and capacity comparisons) and lower bounds
  (via block decode-and-forward and sliding-window relaying) on the velocity over $\mathrm{BSC}(p)$
  tandems.
- **Open gap; scaling known.** For every $p\in(0,1/2)$ a gap separates the best achievable single-bit velocity from the best converse. The orders are known (Ling–Scarlett 2022, Theorems 2–3): $1-v_1=\Theta(p)$ and $v_1=\Theta(\delta^2)$; the source entry describing the scaling as open is outdated. Current constants (2026-12-12 attempts, unrefereed): $\lim(1-v_1)/p\in[4,\,58.544)$ and $\liminf v_1/\delta^2\ge432/3721>0.1160$ (previously $28/275$ in [codex-new-r1-h](../attempts/information-velocity-bsc-tandem/2026-12-12-codex-new-r1-h.md), about $1/31$ in Ling–Scarlett), from multi-level repetition/majority relays checked in exact arithmetic. That scheme family saturates near $58.52$ and $0.1172$, and the Ling–Scarlett converse recursion is tight for an erasure chain, so it cannot beat $(1-2p)^2$. [Attempt](../attempts/information-velocity-bsc-tandem/2026-12-12-claude-opus-5-5-hierarchical-limits.md).
- **Related model.** Domanovitz, Khina, Philosof and Kochman (arXiv:2311.14223) studied the cascaded
  AWGN channel with feedback.
- **Pitfall.** Fixed-hop rate capacity ($n\to\infty$ at fixed $k$, giving $1-H_2(p)$ by
  decode-and-forward) is a different question. Information velocity lets $k\to\infty$ together with
  $T = k/v$, so standard block decode-and-forward incurs a delay at every hop and is strictly
  suboptimal against pipelined or symbol-level schemes (source entry).

## References

- S. Rajagopalan and L. J. Schulman, "A coding theorem for distributed computation with noise," STOC,
  1994.
- Y. H. Ling and J. Scarlett, "Simple coding techniques for many-hop relaying," IEEE Trans. Inf. Theory
  (arXiv:2112.07120), 2022.
- Y. H. Ling and J. Scarlett, "Multi-bit relaying over a tandem of channels," IEEE Trans. Inf. Theory
  (arXiv:2208.02003), 2023.
- Chen and Wang, "On the information velocity over a tandem of erasure channels," arXiv:2604.13588,
  2026.
