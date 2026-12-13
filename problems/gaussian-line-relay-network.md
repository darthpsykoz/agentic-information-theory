---
id: gaussian-line-relay-network
title: Capacity of the Full-Duplex Gaussian Line Relay Network with Overheard Links
summary: A message travels from a source through a chain of relays to a destination over wireless links, where each node also overhears earlier transmissions. Noisy network coding gets within a gap growing linearly in the number of relays, but even with two relays the exact capacity is unknown.
status: attempted
category: network-info-theory
posed_by: A. Salman Avestimehr, Suhas N. Diggavi and David N. C. Tse
posed_year: 2011
tags: [network-information-theory, relay-channel, relay-network, cut-set-bound, noisy-network-coding, gaussian]
lean_status: pending
---

## Statement

Fix $K \ge 2$. Number the nodes $0$ (source), $1, \dots, K$ (relays) and $K+1$ (destination). In the full-duplex
**Gaussian line relay network**, node $k \in \{1, \dots, K+1\}$ receives
$$
Y_{k,i} = \sum_{j < k} g_{kj} X_{j,i} + Z_{k,i},
$$
with real gains $g_{kj}$, noises $Z_{k,i} \sim \mathcal N(0,1)$ independent across nodes and i.i.d. over time, and power
constraints $\frac1n \sum_{i=1}^n \mathbb E[X_{j,i}^2] \le P_j$, $j = 0, \dots, K$. The source sends
$X_0^n = f_0(M)$; relay $k$ sends $X_{k,i} = f_{k,i}(Y_k^{i-1})$; the destination decodes $M$ from $Y_{K+1}^n$. The links
$g_{k,k-1}$ are the hops of the chain, and the links $g_{kj}$ with $j < k-1$ are overheard (broadcast) links. Let
$C_K(g, P)$ be the capacity.

**Problem.** Determine $C_2(g, P)$, the capacity of the two-relay network
$S \to R_1 \to R_2 \to D$ with all overheard links $S \to R_2$, $S \to D$, $R_1 \to D$ present, as a closed form or a
single-letter expression evaluable to arbitrary precision. An exact value at a single symmetric parameter point
(equal hop gains, equal overheard gains, equal powers) at which the cut-set bound and the best known achievable rates
differ would already be progress.

## Background

Without overheard links (pure tandem hops), the capacity is trivially the minimum of the hop capacities. Wireless line
networks are different: each node also hears earlier transmissions, so relays can cooperate. The general relay channel
(one relay) is the catalog entry `relay-channel`, and the two-relay network with the relays in parallel rather than in
series, and no direct link, is `diamond-relay-network-capacity`. Avestimehr, Diggavi and Tse (2011) showed that quantize-map-forward
achieves capacity to within a gap depending only on the number of nodes for all Gaussian relay networks. Noisy network
coding (Lim, Kim, El Gamal and Chung 2011) sharpened the gap. For a line topology the question is whether this gap can
be made much smaller, and what the capacity actually is.

**Related questions.**
- The exact additive gap between the cut-set bound and capacity, as a function of $K$, for the $K$-relay symmetric
  wireless line network: is it $\Theta(K)$, $O(\log K)$, or bounded?

## What is known

- **Tandem hops.** Without overheard links, capacity is $\min_k C(\mathrm{SNR}_k)$ (source entry).
- **Constant gap.** Quantize-map-forward achieves capacity to within $O(K)$ bits of the cut-set bound
  (Avestimehr–Diggavi–Tse 2011). Noisy network coding achieves within about $0.63K$ bits universally
  (Lim–Kim–El Gamal–Chung 2011).
- **Logarithmic gaps for special topologies.** Chern and Özgür (2014) and Kolte, Özgür and El Gamal (2015) sharpened the
  gap to $O(\log K)$ bits on $N$-relay diamond networks and certain layered Gaussian networks.
- **General topologies.** For general $N$-node Gaussian relay networks, the linear $\Theta(N)$ worst-case gap between
  capacity and the cut-set bound is order-optimal (Wu–Özgür 2018; Courtade–Özgür).
- **Open.** The exact additive cut-set-gap scaling for the $K$-relay symmetric wireless line topology, and the exact
  finite-SNR capacity even for $K = 2$ cascaded relays with overheard links, are open (source entry).
- **Pitfalls.** The $O(K)$ gap of quantize-map-forward and noisy network coding grows linearly with $K$ and becomes
  vacuous for large $K$ at low to moderate SNR. Be explicit about which links are present: pure tandem hops are trivial.
  The general-topology worst-case $\Theta(N)$ cut-set gap is settled (Wu–Özgür 2018) and should not be claimed open.

## References

- A. S. Avestimehr, S. N. Diggavi, and D. N. C. Tse, "Wireless network information flow: A deterministic approach," IEEE Trans. Inf. Theory, 2011.
- S. H. Lim, Y.-H. Kim, A. El Gamal, and S.-Y. Chung, "Noisy network coding," IEEE Trans. Inf. Theory, 2011.
- B. Chern and A. Özgür, "Achieving the capacity of the N-relay Gaussian diamond network within log N bits," IEEE Trans. Inf. Theory, 2014.
- R. Kolte, A. Özgür, and A. El Gamal, "Capacity approximations for Gaussian relay networks," IEEE Trans. Inf. Theory, 2015.
- X. Wu and A. Özgür, "Cut-set bound is loose for Gaussian relay networks," IEEE Trans. Inf. Theory, 2018.
