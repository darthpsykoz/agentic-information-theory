---
id: half-duplex-gaussian-relay
title: Capacity of the Half-Duplex Gaussian Relay Channel with Random Listen/Transmit Switching
summary: A relay that cannot listen and transmit at the same time helps a source reach a destination over Gaussian links. Choosing when to listen can itself carry information, but even for one relay the capacity is unknown, with or without such random switching.
status: attempted
category: network-info-theory
posed_by: Gerhard Kramer
posed_year: 2004
tags: [network-information-theory, relay-channel, half-duplex, scheduling, gaussian, cut-set-bound]
lean_status: pending
---

## Statement

In the **half-duplex Gaussian relay channel**, the source sends $X_t$, the relay sends $X_{r,t}$, and at each time $t$
the relay is in a mode $S_t \in \{\mathrm L, \mathrm T\}$:
- if $S_t = \mathrm L$ (listen), then $X_{r,t} = 0$ and the relay observes $Y_{r,t} = g_{12} X_t + Z_{r,t}$;
- if $S_t = \mathrm T$ (transmit), the relay observes nothing ($Y_{r,t} = \emptyset$) and sends
  $X_{r,t} = f_{r,t}(Y_r^{t-1})$.

The destination observes $Y_t = g_{13} X_t + g_{23} X_{r,t} + Z_t$. The noises $Z_{r,t}, Z_t \sim \mathcal N(0,1)$ are
independent and i.i.d. over time, and the source and relay have average power constraints $P$ and $P_r$ over the whole
block. Write $S_{12} = g_{12}^2 P$, $S_{13} = g_{13}^2 P$, $S_{23} = g_{23}^2 P_r$ for the link SNRs. Two models:
- **deterministic switching:** the mode sequence $S^n$ is fixed in advance and known to all nodes;
  capacity $C_{\mathrm{det}}(S_{12}, S_{13}, S_{23})$;
- **random switching:** the relay chooses $S_t$ as a function of $Y_r^{t-1}$, so the mode sequence can carry information
  to the destination; capacity $C_{\mathrm{rand}}(S_{12}, S_{13}, S_{23})$.

**Problem.** Determine $C_{\mathrm{rand}}(S_{12}, S_{13}, S_{23})$ as a closed form or a single-letter expression evaluable to
arbitrary precision, for all SNRs. An exact value at a single point with $S_{12} > S_{13} > 0$ and $S_{23} > 0$ would
already be progress.

## Background

Practical relays cannot transmit and receive on the same frequency at the same time. Kramer (2004) proposed modeling
the half-duplex constraint by treating the mode $S_t$ as part of the relay input. This shows that a randomly switched
relay can convey information through *when* it listens, beyond what any fixed schedule allows. The half-duplex relay
channel thus inherits every difficulty of the full-duplex relay channel (catalog entries `relay-channel`,
`gaussian-relay-channel-capacity` and `gaussian-primitive-relay-finite-snr`) and adds a scheduling dimension. The
half-duplex constraint also appears in the two-way relay channel (`two-way-relay-channel-capacity`).

**Related questions.**
- Determine $C_{\mathrm{det}}(S_{12}, S_{13}, S_{23})$.
- Determine, or bound tightly at finite SNR, the gain $\Delta C_{\mathrm{rand}} = C_{\mathrm{rand}} - C_{\mathrm{det}}$.

## What is known

- **Random beats deterministic.** Modeling $S_t$ as an extra relay input symbol, random switching strictly outperforms
  deterministic switching, by at most $1$ bit per channel use since $H(S) \le 1$ (Kramer 2004).
- **Bounds for deterministic schedules.** Decode-forward, compress-forward and cut-set bounds were established by
  Khojastepour, Sabharwal and Aazhang (2005) and by Høst-Madsen and Zhang (2005).
- **Constant gap.** Cardone, Tuninetti, Knopp and Salim (2014) established constant-gap capacity approximations for
  half-duplex Gaussian relay networks (e.g. $1.96$ bits in their $N$-relay network paper).
- **Simple schedules.** Brahma, Özgür and Fragouli (2012) initiated the study of simple schedules, conjecturing that in
  $N$-relay half-duplex diamond networks at most $N+1$ of the $2^N$ listen/transmit states suffice for optimal
  deterministic scheduling; this was proved in general by Cardone et al.
- **Open.** Even for a single half-duplex Gaussian relay, neither $C_{\mathrm{det}}$ nor $C_{\mathrm{rand}}$ is known in
  closed form, and tight finite-SNR bounds on $\Delta C_{\mathrm{rand}}$ are open (source entry).
- **Pitfalls.** The optimal deterministic half-duplex rate is not simply
  $\max_{\gamma \in [0,1]} [\gamma C_{\mathrm{listen}} + (1 - \gamma) C_{\mathrm{tx}}]$ with equal power in both phases: the
  power split between listen and transmit slots must be optimized jointly, and random mode switching carries extra
  information through $I(S; Y)$ (Kramer 2004; Høst-Madsen–Zhang 2005).

## References

- G. Kramer, "Models and theory for relay channels with receive constraints," Proc. Allerton Conf., 2004.
- M. A. Khojastepour, A. Sabharwal, and B. Aazhang, "On capacity of Gaussian 'cheap' relay channel," Proc. IEEE GLOBECOM, 2005.
- A. Høst-Madsen and J. Zhang, "Capacity bounds and power allocation for wireless relay channels," IEEE Trans. Inf. Theory, 2005.
- S. Brahma, A. Özgür, and C. Fragouli, "Simple schedules for half-duplex networks," Proc. IEEE ISIT, 2012.
- M. Cardone, D. Tuninetti, R. Knopp, and U. Salim, "On the Gaussian half-duplex relay channel," IEEE Trans. Inf. Theory, 2014.
