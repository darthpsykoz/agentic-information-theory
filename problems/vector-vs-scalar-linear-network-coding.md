---
id: vector-vs-scalar-linear-network-coding
title: Gap Between Vector-Linear and Scalar-Linear Network Coding Capacity
summary: When vector-linear capacity is at most one, how large can its advantage over scalar-linear capacity be as the total number of edges and messages grows?
status: attempted
category: network-coding
posed_by: Agentic Information Theory (normalized formulation)
posed_year: 2026
tags: [network-coding, linear-network-coding, vector-linear-codes, scalar-linear-codes, capacity-gap]
lean_status: pending
---

## Statement

A **network** $\mathcal{N}$ is a finite directed acyclic multigraph with unit-capacity edges, a set of independent messages, each
generated at a source node, and a set of sink nodes, each demanding a subset of the messages. For integers $k, n \ge 1$ and a
finite field $\mathbb{F}_q$, a **$(k, n)$ linear code over $\mathbb{F}_q$** assigns each message a value in $\mathbb{F}_q^k$ and each edge a value in $\mathbb{F}_q^n$, such that
the value on every edge is an $\mathbb{F}_q$-linear function of the messages generated at its tail and the values on the edges entering
its tail, and every sink recovers its demanded messages as an $\mathbb{F}_q$-linear function of the messages generated at it and
the values on its incoming edges.

- The **vector-linear capacity** is $C_{\mathrm{vec}}(\mathcal{N}) = \sup\{k/n : \text{a } (k, n) \text{ linear code over some } \mathbb{F}_q \text{ exists}\}$.
- The **scalar-linear capacity** is $C_{\mathrm{sc}}(\mathcal{N}) = \sup\{1/n : \text{a } (1, n) \text{ linear code over some } \mathbb{F}_q \text{ exists}\}$. Equivalently, $1/C_{\mathrm{sc}}(\mathcal{N})$ is the
  least $n$ such that the network with every edge replaced by $n$ parallel unit edges has a scalar linear solution (one field
  symbol per message and per edge) over some finite field.

Then $C_{\mathrm{sc}}(\mathcal{N}) \le C_{\mathrm{vec}}(\mathcal{N})$. A $(k, n)$ code is exactly a scalar linear code on the network in which each message is split into
$k$ sub-messages and each edge into $n$ parallel edges, so the two capacities differ only in whether messages may be split.

**Problem.** Let $M$ count the independent messages. Determine the asymptotic growth of
$$g(s)=\sup\left\{\frac{C_{\mathrm{vec}}(\mathcal N)}{C_{\mathrm{sc}}(\mathcal N)}:
0<C_{\mathrm{sc}}(\mathcal N)\le C_{\mathrm{vec}}(\mathcal N)\le1,\quad |E|+M\le s\right\}.$$
The normalization matters because $(1,n)$ codes cap $C_{\mathrm{sc}}$ at one. Without it, a single
message sent over $m$ parallel edges already gives ratio $m$.

The definition of $C_{\mathrm{sc}}$ through $(1,n)$ codes and the normalization are specific to this formulation.

## Background

Linear network coding achieves the multicast capacity (Li, Yeung and Cai 2003), but not the capacity of general multi-source
networks (Dougherty, Freiling and Zeger 2005). Between scalar and vector linear coding there is a finer hierarchy: vector
codes over $\mathbb{F}_q$ of dimension $m$ use arbitrary $m \times m$ matrices over $\mathbb{F}_q$, which need not commute, whereas scalar codes over $\mathbb{F}_{q^m}$
correspond to the commutative subalgebra $\mathbb{F}_{q^m} \subset M_m(\mathbb{F}_q)$. Networks exist that are vector-linearly solvable but not scalar-linearly
solvable over any field, so the question is how large the rate advantage of vector coding can be.

The gap between nonlinear and vector-linear capacity is the solved catalog entry `linear-network-coding-gap`, and the
decidability of capacity is `network-coding-capacity-decidability`. This entry asks about the gap one level lower in the
hierarchy.

**Related questions.**
- The same question over a fixed field such as $\mathbb{F}_2$, where vector codes over $\mathbb{F}_q$ already simulate scalar codes over $\mathbb{F}_{q^m}$.
- Is the vector-linear capacity $C_{\mathrm{vec}}(\mathcal{N})$ computable?

## What is known

- **Multicast.** For single-source multicast, scalar linear codes suffice over fields with $q \ge |T|$, the number of sinks (Li, Yeung and Cai
  2003, as cited in the source).
- **Insufficiency of linear coding.** Dougherty, Freiling and Zeger (2005, and 2007 via the Vámos matroid) proved that linear codes do not
  achieve the capacity of general multi-source networks (source entry).
- **Vector solvability.** Connelly and Zeger (2018, Part II, Thm. 3.6) give networks admitting a
  vector solution exactly in dimensions divisible by a prescribed integer. Sun, Yang, Long, Yin and Li
  (2016) compare alphabet sizes for multicast, where scalar codes over sufficiently large fields attain capacity.
- **Algorithms.** Ebrahimi and Fragouli (2011) gave algebraic algorithms for vector network coding (source entry, reference only).
- **Growth bounds.** Forwarding each reachable message in its own coordinate gives $g(s)\le s$.
  The [Kneser graph construction](../attempts/vector-vs-scalar-linear-network-coding/2026-12-12-codex-new-r1-d.md)
  and its [referee report](../attempts/vector-vs-scalar-linear-network-coding/2026-12-12-claude-opus-5-5-referee-log-gap.md)
  give a lower bound $\Omega(\log s)$ at $C_{\mathrm{vec}}=1$. The sharp growth rate remains open.
- **Pitfalls.** Over a fixed field $\mathbb{F}_q$, vector codes over $\mathbb{F}_q$ simulate scalar codes over $\mathbb{F}_{q^m}$, so fixed-field separations are partly
  field-size effects. Separation from scalar codes over every field genuinely requires non-commuting $m \times m$ matrices (source
  entry).

## References

- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding," IEEE Trans. Inf. Theory, 2003.
- M. Médard, M. Effros, T. Ho, and D. Karger, "On coding for non-multicast networks," Proc. Allerton Conf., 2003.
- R. Dougherty, C. Freiling, and K. Zeger, "Insufficiency of linear coding in network information flow," IEEE Trans. Inf. Theory, 2005.
- J. Ebrahimi and C. Fragouli, "Algebraic algorithms for vector network coding," IEEE Trans. Inf. Theory, 2011.
- Q. T. Sun, X. Yang, K. Long, X. Yin, and Z. Li, "[On vector linear solvability of multicast networks](https://doi.org/10.1109/TCOMM.2016.2613085)," IEEE Trans. Commun., vol. 64, no. 12, pp. 5096–5107, 2016.
- J. Connelly and K. Zeger, "Linear network coding over rings, Parts I and II," IEEE Trans. Inf. Theory, 2018.
