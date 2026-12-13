---
id: diamond-relay-network-capacity
title: Exact Capacity of the Diamond Relay Network
summary: A source reaches a destination only through two relays that cannot talk to each other; the relays then share a multiple-access channel to the destination. The capacity is known to within a constant number of bits, but not exactly, even when the source-to-relay links are noiseless bit pipes.
status: attempted
category: network-info-theory
posed_by: Brett Schein and Robert G. Gallager
posed_year: 2000
tags: [network-information-theory, relay-channel, diamond-network, multiple-access-channel, cut-set-bound, cooperation]
lean_status: pending
---

## Statement

In the **diamond network**, a source sends a message $M$ to a destination through two
non-communicating relays $R_1, R_2$; there is no direct source–destination link. This entry fixes the
**noiseless-first-hop (primitive) Gaussian diamond**:

- the source sends, before transmission, $\lfloor nC_1 \rfloor$ bits $W_1 = e_1(M)$ to $R_1$ and
  $\lfloor nC_2 \rfloor$ bits $W_2 = e_2(M)$ to $R_2$ over noiseless orthogonal bit pipes, where
  $e_1, e_2$ are arbitrary deterministic functions;
- relay $k$ sends $X_k^n = f_k(W_k)$ with $\frac1n \sum_{i=1}^n \mathbb{E}[X_{k,i}^2] \le P_k$;
- the destination observes $Y_i = X_{1,i} + X_{2,i} + Z_i$ with $Z_i$ i.i.d. $\mathcal{N}(0, 1)$ and
  decodes $M$ from $Y^n$.

A rate $R$ is achievable if $M$ uniform on $\{1, \dots, 2^{nR}\}$ is decoded with error probability
tending to $0$. Let $C(C_1, C_2, P_1, P_2)$ be the supremum of achievable rates.

**Problem.** Determine $C(C_1, C_2, P_1, P_2)$ exactly, as a closed form or single-letter expression
evaluable to arbitrary precision, for a symmetric point $C_1=C_2=c$, $P_1=P_2=P>0$ in the
open interval $c_{\rm th}(P)<c<\tfrac12\log_2(1+4P)$ defined below. One example is $c=1$ bit
and $P=1$. The elementary cut-set argument gives
$$C \le \min\Bigl\{C_1 + C_2,\ C_1 + \tfrac12 \log_2(1 + P_2),\ C_2 + \tfrac12 \log_2(1 + P_1),\
\tfrac12 \log_2\bigl(1 + (\sqrt{P_1} + \sqrt{P_2})^2\bigr)\Bigr\}.$$

## Background

Schein and Gallager (2000) introduced the Gaussian diamond (parallel relay) network. In its general
form (Model A), the first hop is a Gaussian broadcast channel $Y_{r1} = g_1 X + Z_{r1}$,
$Y_{r2} = g_2 X + Z_{r2}$ from the source to the relays, and the second hop is a Gaussian (or
discrete memoryless) MAC $Y = h_1 X_1 + h_2 X_2 + Z$ to the destination. It is the simplest network in
which two relays must cooperate without communicating, and constant-gap results for general relay
networks were first tested on it.

The noiseless-first-hop version (Model B) isolates the coordination problem. Even though the first hop
is noiseless, the source can make the relay inputs $(X_1^n, X_2^n)$ correlated, subject to the
marginal rates $(C_1, C_2)$, using Marton-like or lossy-source-coding ideas; the optimal coordination
lies somewhere between independent transmission, full beamforming (which requires a common message),
and Marton-like correlated coding.

See also the catalog entries `relay-channel` and `gaussian-primitive-relay-finite-snr`.

**Related questions.** (i) The exact capacity of the symmetric Gaussian diamond with a Gaussian
broadcast first hop, $g_1 = g_2 = h_1 = h_2 = 1$. (ii) The exact capacity of discrete memoryless
diamond networks. (iii) Multi-hop and multi-relay generalizations.

## What is known

- **Inner bounds (Schein–Gallager 2000).** Amplify-and-forward, partial decode-and-forward and
  Marton-like coding inner bounds for the Gaussian diamond network.
- **Constant gap (Xue–Sandhu 2007; Avestimehr–Diggavi–Tse 2011).** Capacity is characterized to
  within a universal constant gap ($1$–$2$ bits) via quantize-map-forward / noisy network coding.
- **Special classes (Kang–Ulukus 2011).** Exact capacity for restricted degraded / deterministic
  diamond classes.
- **Symmetric bit pipes.** Set $r=(\sqrt{1+4P^2}-1)/(2P)$ and $c_{\rm th}(P)=\tfrac12\log_2(1/(1-r))$.
  Saeedi Bidokhti and Kramer (2016, Theorem 5) determine capacity for $c\le c_{\rm th}(P)$
  and $c\ge\tfrac12\log_2(1+4P)$. In particular,
  $C(1/2,1/2,1,1)=\tfrac12\log_2((5+\sqrt5)/2)\approx0.9276$ bits.
- **Open gap.** At $P=1$ the remaining interval is approximately $0.6942<c<1.1610$ bits.
  Even tightness of the correlation-optimized cut-set bound there remains open.
- **Pitfalls.** The noiseless-first-hop diamond is not trivial although the first hop is noiseless: the
  source can induce correlation between $(X_1^n, X_2^n)$ subject to the marginal rates $(C_1, C_2)$ via
  Marton / lossy-source-coding ideas (the dual of the broadcast channel).

## References

- B. Schein and R. G. Gallager, "The Gaussian parallel relay network," IEEE ISIT, 2000.
- W. Kang and S. Ulukus, "Capacity of a class of diamond channels," IEEE Trans. Inf. Theory, 2011.
- A. S. Avestimehr, S. N. Diggavi, and D. N. C. Tse, "Wireless network information flow: A
  deterministic approach," IEEE Trans. Inf. Theory, 2011.
- S. Saeedi Bidokhti and G. Kramer, [Capacity Bounds for Diamond Networks with an Orthogonal Broadcast Channel](https://arxiv.org/abs/1510.00994), IEEE Trans. Inf. Theory, 2016, Theorem 5.
