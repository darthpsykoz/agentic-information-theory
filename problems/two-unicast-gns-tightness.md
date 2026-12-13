---
id: two-unicast-gns-tightness
title: Capacity of Directed Two-Unicast Networks and the Generalized Network Sharing Bound
summary: Two senders share a directed network, each sending to its own receiver. The generalized network sharing (GNS) cut bound is known not to be tight in general (Crossfire network, Kamath–Tse–Anantharam 2011). Determining which networks make GNS tight, or deciding feasibility of rate pair (1, 2) on integer-capacity two-unicast DAGs, remains open.
status: attempted
category: network-coding
posed_by: Sudeep Kamath, David Tse and Venkat Anantharam
posed_year: 2011
tags: [network-coding, multiple-unicast, two-unicast, cut-set-bound, capacity-region]
lean_status: pending
---

## Statement

Let $G = (V, E)$ be a finite directed acyclic graph with positive rational edge capacities $c_e$, and let $(s_1, t_1)$, $(s_2, t_2)$ be two
source–destination pairs. Source $s_i$ holds a message $W_i$, the two messages are independent, and $t_i$ must decode $W_i$. The
**capacity region** $\mathcal{C}(G)$ is the closure of the set of rate pairs $(R_1, R_2)$ achievable by network codes with vanishing error
probability (each edge $e$ carrying at most $c_e$ bits per channel use on average, with arbitrary coding at the nodes). For
$S \subseteq E$ write $c(S) = \sum_{e \in S} c_e$, and let $\mathrm{mincut}(s_i; t_i)$ be the minimum capacity of an $s_i$–$t_i$ edge cut.

A set $S \subseteq E$ is a **GNS cut** if in $G - S$ there is no path from $s_1$ to $t_1$, no path from $s_2$ to $t_2$, and no path from $s_2$ to $t_1$
or no path from $s_1$ to $t_2$. The **generalized network sharing (GNS) outer bound** is
$$\mathcal{R}_{\mathrm{GNS}}(G) = \{(R_1, R_2) \ge 0 : R_1 \le \mathrm{mincut}(s_1; t_1),\ R_2 \le \mathrm{mincut}(s_2; t_2),\ R_1 + R_2 \le c(S) \text{ for every GNS cut } S\}.$$
Kamath, Tse and Anantharam proved $\mathcal{C}(G) \subseteq \mathcal{R}_{\mathrm{GNS}}(G)$.

**Problem (two-unicast capacity beyond GNS).** Kamath, Tse, and Anantharam (NetCod 2011, §IV-C; Kamath, Anantharam, Tse, and Wang, *IEEE Trans. Inf. Theory* 2018, §III-C) already showed via the *Crossfire* network that $\mathcal{C}(G) \subsetneq \mathcal{R}_{\mathrm{GNS}}(G)$ in general. The remaining open problems are:
1. Give a computable (e.g., graph-theoretic or finite linear-programming) criterion for the feasibility of the rate pair $(1, 2)$ on directed acyclic two-unicast networks with integer edge capacities.
2. Characterize the class of directed acyclic two-unicast networks for which the GNS outer bound $\mathcal{R}_{\mathrm{GNS}}(G)$ is tight (or determine a computable exact formula for $\mathcal{C}(G)$ for general rational capacities).

## Background

Multiple-unicast is the basic traffic pattern in communication networks, and directed multiple-unicast network coding is
where linear coding, routing and cut bounds all part ways. With one session, max-flow min-cut gives the capacity, and with
one source and many sinks, so does the network coding theorem of Ahlswede, Cai, Li and Yeung (2000). With two unicast
sessions on a directed network, coding already strictly beats routing (the butterfly network supports $(1, 1)$, while routing
achieves sum rate $1$), but the capacity region is not known in general. A general implicit characterization exists in terms
of the closure of the entropic region (Yan, Yeung and Zhang 2012), but it is not computable in any known way.

The undirected multiple-unicast question, where coding is conjectured to give no gain, is the catalog entry
`undirected-network-coding-li-li`; the computability of general network coding capacity is
`network-coding-capacity-decidability`.

**Related questions.**
- **Three unicast sessions.** Characterize the symmetric rate of directed 3-unicast networks with unit edge capacities, or give a
  computable criterion for the feasibility of $(1, 1, 1)$.
- A finite linear program or graph-cut criterion for the full 2-unicast capacity region with arbitrary rational capacities.

## What is known

- **One session and multicast.** For $k = 1$ and for single-source multicast, max-flow min-cut gives the capacity (Ford–Fulkerson;
  Ahlswede, Cai, Li and Yeung 2000) (source entry).
- **Rate $(1, 1)$ with unit capacities.** Wang and Shroff (2010) gave a graph-theoretic necessary and sufficient condition for the
  feasibility of $(1, 1)$ in a directed 2-unicast network with unit edge capacities, and showed that binary XOR coding suffices
  (source entry).
- **GNS bound and Crossfire refutation.** Kamath, Tse, and Anantharam (NetCod 2011, §IV-C) and Kamath, Anantharam, Tse, and Wang (*IEEE Trans. Inf. Theory* 2018, §III-C) introduced the GNS outer bound and showed via the Crossfire network that it is *not* tight for all directed 2-unicast networks; the original catalog entry erroneously described GNS tightness as an open 2014 conjecture.
- **Three or more sessions.** For $k \ge 3$ directed unicast sessions, even rate $(1, 1, 1)$ on unit-capacity DAGs can require
  non-Shannon information inequalities (Dougherty, Freiling and Zeger 2005–2011) (source entry).
- **Implicit characterization.** Yan, Yeung and Zhang (2012) characterized the achievable rate region of acyclic multi-source
  multi-sink network coding implicitly, via the closure of the entropic region (source entry).
- **Open.** Feasibility of rate pair $(1, 2)$ on integer-capacity directed 2-unicast DAGs, characterizing the class of networks where GNS is tight, and the symmetric rate of 3-unicast unit-capacity directed DAGs.
- **Pitfalls.** Unlike undirected networks, directed 2-unicast coding strictly beats routing. Wang–Shroff settles only the
  feasibility of $(1, 1)$ on unit-capacity DAGs, not $(1, 2)$ or general weighted edges. Do not re-prove that GNS fails in general (already settled by Crossfire in 2011/2018).

## References

- R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, "Network information flow," IEEE Trans. Inf. Theory, 2000.
- C.-C. Wang and N. B. Shroff, "Pairwise intersession network coding on directed networks," IEEE Trans. Inf. Theory, 2010.
- S. Kamath, D. Tse, and V. Anantharam, "Generalized network sharing outer bound and the two-unicast problem," Proc. IEEE Int. Symp. Network Coding (NetCod), 2011.
- X. Yan, R. W. Yeung, and Z. Zhang, "An implicit characterization of the achievable rate region for acyclic multisource multisink network coding," IEEE Trans. Inf. Theory, 2012.
- S. Kamath, V. Anantharam, D. Tse, and C.-C. Wang, "The two-unicast problem," IEEE Trans. Inf. Theory, 2018.
