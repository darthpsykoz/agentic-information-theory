---
id: collision-channel-ternary-feedback
title: Maximum Stable Throughput of the Slotted Collision Channel with Ternary Feedback
summary: Infinitely many users share a slotted channel where simultaneous packets collide, and everyone hears only whether each slot was idle, a success, or a collision. The best possible stable throughput has been stuck between about 0.4878 and 0.5683 packets per slot for almost forty years.
status: attempted
category: network-info-theory
posed_by: Robert G. Gallager; B. S. Tsybakov and V. A. Mikhailov
posed_year: 1978
tags: [network-information-theory, random-access, collision-channel, feedback, multiple-access, contention-resolution]
lean_status: pending
---

## Statement

Consider the classical infinite-population slotted collision channel. New packets arrive according to a Poisson process
of rate $\lambda$ packets per slot, each at a distinct, uncoordinated user. In each slot every user holding a packet either
transmits it or stays silent. If exactly one packet is transmitted it succeeds; if two or more are transmitted they collide
and are all lost (and must be retransmitted later). At the end of slot $t$ all users observe the common **ternary feedback**
$$
F_t \in \{0 \ (\text{idle}),\ 1 \ (\text{success}),\ e \ (\text{collision, i.e. } \ge 2)\}.
$$
A decentralized collision-resolution algorithm (CRA) decides whether a user transmits in a slot as a function of that
user's packet arrival time, the feedback history $F_1, \dots, F_{t-1}$, and possibly private randomness. Let $C_{\mathrm{RA}}$ be
the supremum of arrival rates $\lambda$ for which some CRA achieves finite expected packet delay (equivalently, the maximum
stable throughput).

**Problem.** Determine $C_{\mathrm{RA}}$. It is known that $0.48776 \le C_{\mathrm{RA}} \le 0.5683$. Improving either bound by any
amount would be progress: a CRA stable at some $\lambda > 0.48776$, or a converse $C_{\mathrm{RA}} < 0.5683$.

## Background

The problem was posed in the wake of ALOHA, whose throughput is $1/e \approx 0.3679$ (Abramson 1970), and it is highlighted
in Cover and Gopinath (1987) and in Ephremides and Hajek (1998) as a basic open question where information theory meets
networking. Tree (splitting) algorithms of Capetanakis (1979) and Tsybakov–Mikhailov (1978) showed that feedback can be
exploited to beat ALOHA. Gallager's first-come-first-served splitting algorithm (1978), refined by Mosely and Humblet (1985)
and Vvedenskaya and Pinsker (1983), gives the best known rate. The related many-user Gaussian setting with physical-layer coding is the
catalog entry `unsourced-random-access-limits`.

## What is known

- **Achievability.** ALOHA gives $1/e \approx 0.3679$ (Abramson 1970). Tree algorithms reach $0.4295$ (Capetanakis 1979;
  Tsybakov–Mikhailov 1978). FCFS splitting reaches $0.4871$ (Gallager 1978). The current best lower bound is
  $C_{\mathrm{RA}} \ge 0.48776$ (Mosely–Humblet 1985; Vvedenskaya–Pinsker 1983).
- **Converses.** Successive upper bounds: $0.744$ (Pippenger 1981), $0.6731$ (Molle 1982), $0.6126$ (Cruz–Hajek 1982),
  $0.587$ (Tsybakov–Mikhailov 1980), $0.578$ (Zhang–Berger 1985), and the still-standing $C_{\mathrm{RA}} \le 0.5683$
  (Tsybakov–Likhanov 1987).
- **Open.** $C_{\mathrm{RA}} \in [0.4878, 0.5683]$ for nearly 40 years. Beating $0.4878$ (even by $10^{-4}$, e.g. with
  non-FCFS or memory-exploiting decentralized CRAs) or pushing the converse strictly below $0.5683$ is open (source entry).
- **Pitfalls.** Changing the feedback model changes the problem: exact collision-multiplicity feedback, binary
  collision/no-collision feedback, multipacket reception, or physical-layer coding across slots (as in unsourced random
  access) are different problems. Under exact multiplicity feedback, throughput exceeds $0.532$, and approaches $1$ with
  linear combinations (source entry). The classical problem restricts feedback to ternary $\{0, 1, e\}$ with collisions
  destroying all packets.

## References

- R. G. Gallager, "Conflict resolution in random access broadcast networks," AFOSR Workshop, 1978.
- J. Mosely and P. A. Humblet, "A class of efficient contention resolution algorithms for multiple access channels," IEEE Trans. Commun., 1985.
- B. S. Tsybakov and N. B. Likhanov, "Upper bound on the capacity of a random multiple-access system," Probl. Peredachi Inf., 1987.
- A. Ephremides and B. Hajek, "Information theory and communication networks: An unconsummated union," IEEE Trans. Inf. Theory, 1998.
