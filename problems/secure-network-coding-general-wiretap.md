---
id: secure-network-coding-general-wiretap
title: Secure Network Coding Capacity for General Wiretap Collections
summary: A source multicasts a secret message through a network while an eavesdropper may tap any one set of links from a given list. If the list is all sets of k links, the answer is the min-cut minus k. For general lists no computable formula is known, and linear codes are not enough.
status: attempted
category: security-privacy
posed_by: Ning Cai and Raymond W. Yeung
posed_year: 2002
tags: [secure-network-coding, wiretap-network, network-coding, information-theoretic-security, non-shannon-inequalities, field-size]
lean_status: pending
---

## Statement

Let $G = (V, E)$ be a finite directed acyclic multigraph with a source node $s$ and a set of
sink nodes $T \subseteq V \setminus \{s\}$. Every edge has unit capacity: in a code of block
length $n$, each edge $e$ carries a symbol $Y_e \in \{0,1\}^n$. The source holds a uniform
secret message $M \in \{1, \dots, 2^{\lceil nR \rceil}\}$ and independent private randomness;
every edge leaving $s$ carries a function of these, and every other edge leaving a node $v$
carries a function of the symbols on the edges entering $v$. Each sink $t \in T$ outputs an
estimate $\hat{M}_t$ from its incoming symbols. A **wiretap collection** is a family
$\mathcal{Z} \subseteq 2^E$; the eavesdropper observes $Y_Z = (Y_e)_{e \in Z}$ for one
(unknown) $Z \in \mathcal{Z}$.

A rate $R$ is **weakly securely achievable** if there are codes with
$\max_{t \in T} \Pr[\hat{M}_t \ne M] \to 0$ and $\max_{Z \in \mathcal{Z}} \frac{1}{n} I(M; Y_Z) \to 0$;
it is **perfectly securely achievable** if moreover there are codes with zero decoding error
and $I(M; Y_Z) = 0$ for every $Z \in \mathcal{Z}$. Let $C_s^{\mathrm{w}}(G, T, \mathcal{Z})$ and
$C_s^{\mathrm{p}}(G, T, \mathcal{Z})$ be the suprema of such rates.

**Problem.** Give a computable characterization of the secure multicast capacity
$C_s(G, T, \mathcal{Z})$ (either $C_s^{\mathrm{w}}$ or $C_s^{\mathrm{p}}$) for general wiretap collections $\mathcal{Z}$ (beyond the uniform
case $\mathcal{Z} = \binom{E}{\le k}$). An answer is an algorithm that, given
$(G, T, \mathcal{Z})$ and a precision, approximates the capacity to that precision, together
with a proof; or a proof that no such algorithm exists.

## Background

Cai and Yeung introduced the wiretap network in 2002 and showed that, for a single multicast
source and an eavesdropper who may tap any $k$ edges, the secure capacity is the min-cut minus
$k$, achieved by linear codes over a large enough field. Secure network coding is the network
analogue of Wyner's wiretap channel, and its general form joins two hard problems: network
coding capacity and the characterization of entropy vectors.

With a non-uniform wiretap collection the max-flow min-cut structure breaks immediately, even
with one sink. The problem is then tied to non-Shannon information inequalities, and linear
coding is strictly insufficient. Compare the catalog entry `network-coding-capacity-decidability`,
which asks the computability question for (non-secure) multi-source network coding, and
`multi-receiver-wiretap-channel` and `wiretap-channel-compound-secrecy` for channel versions.

**Related questions.** (i) Does weak secrecy capacity always equal perfect secrecy capacity,
$C_s^{\mathrm{w}} = C_s^{\mathrm{p}}$, for every $(G, T, \mathcal{Z})$? (ii) For uniform
$\mathcal{Z} = \binom{E}{k}$, determine the minimum field size $q(G, T, k)$ for linear secure
multicast, tightening the $\binom{|E|}{k}$-type upper bound of Feldman, Malkin, Stein and
Servedio. (iii) Multiple secure unicast sessions.

## What is known

- **Uniform wiretapper:** for single-source multicast with
  $\mathcal{Z} = \binom{E}{k}$, $C_s = C_{\mathrm{min\text{-}cut}} - k$, where
  $C_{\mathrm{min\text{-}cut}} = \min_{t \in T} \mathrm{mincut}(s, t)$, achievable linearly over a
  sufficiently large $\mathbb{F}_q$ (Cai and Yeung 2002, 2011).
- **Field size:** Feldman, Malkin, Stein and Servedio (2004) showed that minimizing the field
  size $q$ is tied to generalized Hamming weights and MDS codes; their upper bound is of order
  $\binom{|E|}{k}$.
- **Non-uniform wiretap collections:** even with a single sink ($|T| = 1$) and arbitrary
  $\mathcal{Z}$, Cui, Ho and Kliewer (2013) and Chan and Grant (2014) proved that the capacity
  requires non-Shannon entropy inequalities and that linear coding is strictly insufficient.
- **Open:** no computable characterization exists for general $(G, T, \mathcal{Z})$ or for
  multiple secure unicast sessions; the optimal field size and the weak-versus-perfect question
  are also open.
- **Pitfalls.** The formula $C_{\mathrm{min\text{-}cut}} - k$ holds only when $\mathcal{Z}$
  consists of all edge subsets of size at most $k$ and there is a single multicast source.

## References

- N. Cai and R. W. Yeung, "Secure network coding on a wiretap network," IEEE Trans. Inf.
  Theory, 2011.
- J. Feldman, T. Malkin, C. Stein, and R. A. Servedio, "On the capacity of secure network
  coding," Allerton, 2004.
- T. Cui, T. Ho, and J. Kliewer, "Achievable strategies for general secure network coding,"
  IEEE Trans. Inf. Theory, 2013.
- T. Chan and A. Grant, "Capacity bounds for secure network coding," IEEE Trans. Inf. Theory,
  2014.
