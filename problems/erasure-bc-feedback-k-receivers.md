---
id: erasure-bc-feedback-k-receivers
title: Feedback Capacity Region of the K-Receiver Packet Erasure Broadcast Channel (K ≥ 4)
summary: A transmitter broadcasts packets to several receivers, each of which loses packets at random and reports back which ones arrived. Network coding of overheard packets achieves the capacity for up to three receivers, but for four or more receivers with different loss rates the exact region is unknown.
status: attempted
category: network-info-theory
posed_by: Leonidas Georgiadis and Leandros Tassiulas; Chih-Chun Wang
posed_year: 2009
tags: [network-information-theory, broadcast-channel, feedback, erasure-channel, network-coding]
lean_status: pending
---

## Statement

Fix $K \ge 4$, a finite field $\mathbb F_q$, and erasure probabilities $\varepsilon_1, \dots, \varepsilon_K \in (0,1)$. In the
$K$-receiver **packet erasure broadcast channel**, at each slot $t$ the transmitter sends $X_t \in \mathbb F_q$ and receiver $k$
observes $Y_{k,t} = X_t$ if $E_{k,t} = 0$ and an erasure symbol if $E_{k,t} = 1$. The erasure indicators $E_{k,t}$ are
independent across receivers and over time, with $\Pr[E_{k,t} = 1] = \varepsilon_k$. After slot $t$ the transmitter learns the
whole erasure pattern $(E_{1,t}, \dots, E_{K,t})$ through noiseless ACK/NACK feedback, so $X_t$ may depend on the messages and
on all past erasure patterns. The transmitter sends independent private messages $M_1, \dots, M_K$, and receiver $k$ decodes $M_k$.
Rates are measured in $\mathbb F_q$-symbols per slot. Let $\mathcal C^{(K)}_{\mathrm{FB}}(\varepsilon_1, \dots, \varepsilon_K)$ be
the feedback capacity region.

**Problem.** Determine $\mathcal C^{(4)}_{\mathrm{FB}}(\varepsilon_1, \dots, \varepsilon_4)$ for all
$(\varepsilon_1, \dots, \varepsilon_4) \in (0,1)^4$ (with distinct erasure probabilities the first open case), as an explicit
finite system of linear inequalities in $(R_1, \dots, R_4)$ whose coefficients are explicit functions of the erasure
probabilities.

## Background

Without feedback the erasure broadcast channel with independent erasures is stochastically degraded, and time-sharing is
optimal: $\sum_k R_k / (1 - \varepsilon_k) \le 1$. With feedback, the transmitter knows which receivers hold which packets, and it
can send XOR (linear) combinations of packets that are useful to several receivers at once. This strictly enlarges the
capacity region. The packet erasure broadcast channel with feedback is the cleanest setting in which feedback provably helps
a broadcast channel, and it is the model behind network-coded retransmission schemes in wireless downlinks. The general
discrete memoryless broadcast channel with feedback is the catalog entry `dmbc-with-feedback`, which records the two-receiver
erasure case as solved.

**Related questions.**
- Does linear inter-session (XOR) network coding achieve the full feedback capacity region for every four-receiver
  asymmetric erasure channel, or is nonlinear feedback coding necessary?
- The same question for correlated erasures with an arbitrary joint law $p(e_1, \dots, e_K)$.

## What is known

- **No feedback.** The channel is stochastically degraded for i.i.d. erasures and time-sharing is optimal,
  $\sum_k R_k/(1 - \varepsilon_k) \le 1$ (source entry).
- **$K = 2$.** Georgiadis and Tassiulas (2009) established the exact feedback capacity region, matching the
  degraded-broadcast outer bound (Ozarow–Leung-Yan-Cheong).
- **$K = 3$ and symmetric cases.** Wang (2012, arXiv:1010.2436) and Gatzianas, Georgiadis and Tassiulas (2013,
  arXiv:1009.1254) proved the exact capacity for $K = 3$, for symmetric $\varepsilon_1 = \dots = \varepsilon_K$, and for certain
  asymmetric parameter regimes for general $K$, via multi-stage linear network coding and permutation-based degraded outer
  bounds. Wang (2012) also proved that linear network coding achieves capacity for $K = 3$ and for symmetric $K$-user cases
  under specific conditions, and identified strict outer-bound looseness for $K \ge 4$.
- **Outer bound.** The degraded-permutation outer bound is
  $$\sum_{k=1}^K \frac{R_{\pi(k)}}{1 - \prod_{j=1}^k \varepsilon_{\pi(j)}} \le 1 \quad \text{for every permutation } \pi.$$
  It is tight for $K \le 3$ and in some symmetric cases; for $K \ge 4$ with general or correlated erasures it is provably loose
  (Wang 2012).
- **Open.** For $K \ge 4$ receivers with distinct erasure probabilities, the outer bound does not match the best known linear
  coding inner bounds. Closing the gap for $K = 4$, even for independent erasures at a single rate tuple, or proving that
  nonlinear feedback coding is necessary or unnecessary, is open (source entry).
- **Pitfalls.** Proving tightness for $K \ge 4$ requires outer bounds stronger than the degraded-permutation bound, e.g.
  multi-letter or genie-aided bounds (Wang 2012).

## References

- L. Georgiadis and L. Tassiulas, "Broadcast erasure channel with feedback — Capacity and algorithms," Proc. NetCod, 2009.
- C.-C. Wang, "On the capacity of 1-to-K broadcast packet erasure channels with channel output feedback," IEEE Trans. Inf. Theory, 2012, arXiv:1010.2436.
- M. Gatzianas, L. Georgiadis, and L. Tassiulas, "Multiuser broadcast erasure channel with feedback — Capacity and algorithms," IEEE Trans. Inf. Theory, 2013, arXiv:1009.1254.
- W.-C. Kuo and C.-C. Wang, "Robust and optimal opportunistic scheduling for downlink 2-flow network coding," Proc. IEEE INFOCOM, 2013.
