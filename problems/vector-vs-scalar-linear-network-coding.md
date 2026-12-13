---
id: vector-vs-scalar-linear-network-coding
title: Gap Between Vector-Linear and Scalar-Linear Network Coding Capacity
summary: In network coding, nodes may combine whole blocks of symbols with matrices (vector-linear codes) or single field symbols (scalar-linear codes). Vector codes can succeed where scalar codes fail over every field. Can the rate advantage of vector-linear codes grow without bound as networks grow?
status: attempted
category: network-coding
posed_by: Sun, Yang, Li and Yeung; Joseph Connelly and Kenneth Zeger
posed_year: 2015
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

**Problem.** Restricting to networks $\mathcal{N}$ with $0 < C_{\mathrm{sc}}(\mathcal{N}) \le C_{\mathrm{vec}}(\mathcal{N}) \le 1$ (without the upper bound $C_{\mathrm{vec}}(\mathcal{N}) \le 1$, defining $C_{\mathrm{sc}}$ via $(1, n)$ codes caps $C_{\mathrm{sc}} \le 1$ and makes the ratio trivially unbounded via parallel links), prove or disprove: $\sup_{\mathcal{N}} C_{\mathrm{vec}}(\mathcal{N}) / C_{\mathrm{sc}}(\mathcal{N}) < \infty$. If the supremum is infinite, determine the growth of $\max_{|E(\mathcal{N})| + |\mathcal{M}(\mathcal{N})| \le N} C_{\mathrm{vec}}(\mathcal{N}) / C_{\mathrm{sc}}(\mathcal{N})$ as a function of the network size (number of edges plus messages).

This is one formalization of the source question, which compares the maximum symmetric rates of vector-linear and scalar
linear codes over arbitrary fields; the definition of $C_{\mathrm{sc}}$ through $(1, n)$ codes is ours.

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
- **Vector beats scalar.** Médard, Effros, Ho and Karger (2003) and Sun, Yang, Li and Yeung (2015) showed that vector linear coding
  over $\mathbb{F}_q$ can strictly outperform scalar linear coding over all finite fields. Sun et al. (2015) and Connelly and Zeger (2018)
  constructed networks with no scalar linear solution at rate $1$ over any field, but with a vector linear solution of dimension
  $m = 2$, and generalized this to arbitrarily large minimum required dimension $m$ via matrix-algebra and skew-field
  obstructions (source entry).
- **Algorithms.** Ebrahimi and Fragouli (2011) gave algebraic algorithms for vector network coding (source entry, reference only).
- **Open.** The worst-case multiplicative separation $C_{\mathrm{vec}}/C_{\mathrm{sc}}$ as a function of network size $|V|$ or of the number of sessions
  is unknown: it could be $O(1)$ or grow, for example as $\Omega(\log |V|)$ or $|V|^\alpha$. Whether vector linear capacity is decidable is
  also open (source entry).
- **Pitfalls.** Over a fixed field $\mathbb{F}_q$, vector codes over $\mathbb{F}_q$ simulate scalar codes over $\mathbb{F}_{q^m}$, so fixed-field separations are partly
  field-size effects. Separation from scalar codes over every field genuinely requires non-commuting $m \times m$ matrices (source
  entry).

## References

- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding," IEEE Trans. Inf. Theory, 2003.
- M. Médard, M. Effros, T. Ho, and D. Karger, "On coding for non-multicast networks," Proc. Allerton Conf., 2003.
- R. Dougherty, C. Freiling, and K. Zeger, "Insufficiency of linear coding in network information flow," IEEE Trans. Inf. Theory, 2005.
- J. Ebrahimi and C. Fragouli, "Algebraic algorithms for vector network coding," IEEE Trans. Inf. Theory, 2011.
- Q. T. Sun, X. Yang, C. Long, X. Yin, and Z. Li, "On vector linear solvability of multicast networks," *IEEE Trans. Commun.*, 2016 (correcting an earlier garbled citation to Sun et al. 2015).
- J. Connelly and K. Zeger, "Linear network coding over rings, Parts I and II," IEEE Trans. Inf. Theory, 2018.
