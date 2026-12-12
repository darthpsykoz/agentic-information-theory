---
id: multicast-network-code-field-size
title: Minimum Field Size for Scalar Linear Multicast Network Coding at Rate Three
summary: In multicast network coding, one source sends the same data to many receivers, and nodes mix packets with arithmetic over a finite field. How large must the field be, in the worst case, for N receivers? Rate two is solved, with a square-root answer; from rate three the truth lies between square root and linear.
status: attempted
category: network-coding
posed_by: April Rasala Lehman and Eric Lehman; Christina Fragouli and Emina Soljanin
posed_year: 2004
tags: [network-coding, multicast, linear-network-coding, field-size, alphabet-size]
lean_status: pending
---

## Statement

A **multicast network** is a finite directed acyclic multigraph $G=(V,E)$ with unit-capacity edges, a
source $s\in V$ and sinks $t_1,\dots,t_N\in V$, such that every $s$–$t_j$ edge cut has at least $h$ edges.
A **scalar linear network code** of rate $h$ over $\mathbb{F}_q$ works as follows. The source holds
$x\in\mathbb{F}_q^h$. Each edge $e$ carries one symbol $y_e\in\mathbb{F}_q$. If $e$ leaves $s$, $y_e$ is
an $\mathbb{F}_q$-linear function of $x$. Otherwise $y_e$ is an $\mathbb{F}_q$-linear combination of the
symbols on the edges entering the tail of $e$. The code **solves** the network if every sink $t_j$ can
recover $x$, as a linear function of the symbols on its incoming edges, for every $x$.

For such a network $\mathcal{N}$ let $q(\mathcal{N})$ be the least prime power $q$ for which a solving
scalar linear code over $\mathbb{F}_q$ exists. Define the worst case
$$q_{\min}(N,h) = \max\{\,q(\mathcal{N}) : \mathcal{N} \text{ a multicast network with } N \text{ sinks and min-cut } \ge h\,\}.$$

Papers differ slightly in how they normalize this quantity: some round to prime powers, and some
require every larger field to work too. These differences do not affect the growth-rate question
below.

**Problem.** Determine the growth of $q_{\min}(N,3)$ as $N\to\infty$. Is $q_{\min}(N,3) = O(\sqrt N)$,
or does rate $h\ge3$ force $q_{\min}(N,h) = \omega(\sqrt N)$, possibly even $\Theta(N)$? The known
bounds are $\Omega(\sqrt N)$ and $O(N)$.

## Background

Linear network coding over a large enough field achieves the multicast capacity (Li, Yeung and Cai
2003). Jaggi et al. (2005) gave polynomial-time code constructions and showed that a field of size about
the number of sinks always suffices. The field (alphabet) size governs the complexity of encoding and
decoding at every node. So the worst-case field size that the number of sinks forces is a basic
question.

For rate $h=2$ the question is completely solved. Fragouli and Soljanin (2006) reduced code design to a
vertex-coloring problem on a subtree graph and obtained an exact formula of order $\sqrt{2N}$. For
$h\ge3$ the coloring reduction breaks down, and the gap between $\sqrt N$ and $N$ is open. See also the
catalog entries `vector-vs-scalar-linear-network-coding` and `linear-network-coding-gap` for other
questions about linear network codes.

**Related question (undirected multicast coding advantage).** Let $G=(V,E,c)$ be an *undirected*
capacitated graph with a source $s$ and terminal set $T\subseteq V$. The coding advantage is the ratio of
the single-source multicast network-coding throughput to the maximum fractional Steiner-tree packing
(routing) throughput. Determine its supremum $\alpha_{\mathrm{um}}$ over all instances. It is known that
$\alpha_{\mathrm{um}}\in(8/7,2]$ (Li and Li 2004; Agarwal and Charikar 2004). Pinning it down is
equivalent to determining the exact bidirected-cut integrality gap of the Steiner tree relaxation
(Agarwal and Charikar 2004). Do not confuse this with undirected *multiple-unicast*, which is the
catalog entry `undirected-network-coding-li-li`.

## What is known

- **Universal upper bound.** $q_{\min}(N,h)\le N$ for every $h$, and $O(N)$ deterministically (Jaggi,
  Sanders, Chou, Effros, Egner, Jain and Tolhuizen 2005).
- **Rate two solved.** In their normalization, $q_{\min}(N,2) = \lfloor\sqrt{2N-7/4}+1/2\rfloor$, tight for all $N$ (Fragouli and
  Soljanin 2006), via a subtree-decomposition and vertex-coloring equivalence.
- **Lower bound for $h\ge3$.** $q_{\min}(N,h) = \Omega(\sqrt N)$ (Lehman and Lehman 2004).
- **Small $N$.** Sun et al. (2015) and Guang and Yeung refined bounds for small $N$. The exact growth
  rate in $(N,h)$ between $\Omega(\sqrt N)$ and $O(N)$ remains open (source entry).
- **Undirected multicast.** The coding advantage is at most $2$ (Li and Li 2004), using the integrality gap
  of the bidirected-cut relaxation of Steiner tree. Agarwal and Charikar (2004) showed that the
  undirected multicast coding advantage equals that integrality gap. Explicit undirected networks
  achieve coding advantage $8/7\approx1.1429$, and slightly more via fractional Steiner-tree
  integrality-gap constructions, still below $2$ (source entry).
- **Pitfall.** Vector linear coding over $\mathbb{F}_2$ can sometimes beat scalar field-size
  requirements, so always say whether scalar or vector linear network coding is meant (source entry).

## References

- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding," IEEE Trans. Inf. Theory, 2003.

- A. Rasala Lehman and E. Lehman, "Complexity classification of network information flow problems,"
  ACM-SIAM SODA, 2004.
- Z. Li and B. Li, "Network coding: The case of multiple unicast sessions" / "Network coding in
  undirected networks," Allerton / ISIT, 2004.
- A. Agarwal and M. Charikar, "On the advantage of network coding for improving network throughput,"
  IEEE ITW, 2004.
- S. Jaggi, P. Sanders, P. A. Chou, M. Effros, S. Egner, K. Jain, and L. M. G. M. Tolhuizen,
  "Polynomial time algorithms for multicast network code construction," IEEE Trans. Inf. Theory, 2005.
- C. Fragouli and E. Soljanin, "Information flow decomposition for network coding," IEEE Trans. Inf.
  Theory, 2006.
