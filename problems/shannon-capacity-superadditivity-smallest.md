---
id: shannon-capacity-superadditivity-smallest
title: Smallest Graphs Whose Shannon Capacity Is Superadditive under Disjoint Union
summary: Shannon conjectured that using two zero-error channels side by side gives exactly the sum of their capacities; Alon disproved it in 1998. How small can a counterexample be? The total number of vertices lies between 10 and 44, and whether the 5-cycle and 7-cycle already form one is unknown.
status: attempted
category: zero-error
posed_by: Claude Shannon; Noga Alon
posed_year: 1998
tags: [zero-error, shannon-capacity, disjoint-union, strong-product, asymptotic-spectrum, lovasz-theta]
lean_status: pending
---

## Statement

For a finite simple graph $G$, let $\Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k}$ be its
Shannon capacity, where $G^{\boxtimes k}$ is the $k$-fold strong product and $\alpha$ the
independence number. For graphs $G, H$ let $G \sqcup H$ be their disjoint union. Always
$\Theta(G \sqcup H) \ge \Theta(G) + \Theta(H)$ (Shannon 1956). Call the pair $(G, H)$
**superadditive** if the inequality is strict, and let
$$
s^* = \min\{\, |V(G)| + |V(H)| : (G, H) \text{ superadditive} \,\}.
$$

**Problem.** Determine $s^*$. The elementary bounds are $10 \le s^* \le 44$ (see What is known).
Unrefereed 2026-12-12 attempts sharpen this to $12 \le s^* \le 28$: [gemini-b1](../attempts/shannon-capacity-superadditivity-smallest/2026-12-12-gemini-b1.md)
gives a 28-vertex superadditive pair (exact-arithmetic verifier, re-run independently in
[a follow-up](../attempts/shannon-capacity-superadditivity-smallest/2026-12-12-claude-opus-5-5-blob-partners.md), which also records
negative searches below 28); see also [codex-new-r1-c](../attempts/shannon-capacity-superadditivity-smallest/2026-12-12-codex-new-r1-c.md).
An answer is the exact value, with a superadditive pair of that size and a proof that no smaller
pair is superadditive. A specific test case: is $\Theta(C_5 \sqcup C_7) > \Theta(C_5) + \Theta(C_7)$?

## Background

Shannon (1956) conjectured that the zero-error capacity of two channels used side by side (either
one per use) is the sum of the capacities, $\Theta(G \sqcup H) = \Theta(G) + \Theta(H)$. Haemers
(1979) showed that capacity is not multiplicative under the strong product, using the 27-vertex
Schläfli graph and its complement. Alon (1998) disproved Shannon's additivity conjecture with
large Ramsey-type graphs built from polynomial spaces over fields of different characteristics.
Schrijver (2022) and Wigderson and Zuiddam showed that a pair is superadditive exactly when it
is strictly supermultiplicative, $\Theta(G \boxtimes H) > \Theta(G)\Theta(H)$. This turns Haemers'
example into a superadditive pair and makes the size question concrete.

The catalog entry `shannon-capacity-union-product` asks whether $\Theta(G \sqcup H)$ is bounded
in terms of $\max(\Theta(G), \Theta(H))$; `shannon-capacity-computability` asks whether $\Theta$
is computable. This entry asks only for the smallest superadditive pair.

**Related questions (asymptotic spectrum).** Zuiddam (2019) proved, via Strassen's duality, that
$\Theta(G) = \min_{\phi \in \Delta(\mathcal{G})} \phi(G)$, where $\Delta(\mathcal{G})$ is the set of
graph parameters that are additive under $\sqcup$, multiplicative under $\boxtimes$, monotone under
cohomomorphism and normalized ($\phi(K_1) = 1$). (i) Characterize $\Delta(\mathcal{G})$ explicitly
beyond $\vartheta$, the fractional Haemers bounds $\mathcal{H}^{\mathbb{F}}$ and the fractional
clique cover number $\bar{\chi}_f$. (ii) Is there an element of $\Delta(\mathcal{G})$ that beats
$\min\{\vartheta(G), \inf_{\mathbb{F}} \mathcal{H}^{\mathbb{F}}(G)\}$ on $C_7$ or $C_9$? (iii) Does
$\Delta(\mathcal{G})$ contain a computable point outside the known semidefinite and rank families?

## What is known

- **Superadditivity exists:** Alon (1998) disproved Shannon's additivity conjecture with large
  Ramsey-type graphs; the curated source reports that later constructions via Schläfli, Paley and
  odd-cycle-complement graphs shrank the examples to tens of vertices.
- **Supermultiplicativity:** Haemers (1979): the Schläfli graph $S$ (27 vertices) has
  $\Theta(S) \le 7$ and $\Theta(\bar{S}) = 3$, while the diagonal gives
  $\Theta(S \boxtimes \bar{S}) \ge 27 > 21$.
- **Equivalence:** a pair is superadditive iff it is strictly supermultiplicative (Schrijver 2022;
  Wigderson and Zuiddam), as recorded in `shannon-capacity-union-product`.
- **Upper bound $s^* \le 44$ (our elementary observation):** let $G$ be any 22-vertex induced
  subgraph of $S$. Then $\Theta(G)\Theta(\bar{G}) \le \Theta(S)\Theta(\bar{S}) \le 21 < 22 \le
  \Theta(G \boxtimes \bar{G})$, by monotonicity under induced subgraphs and the diagonal. By the
  equivalence, $(G, \bar{G})$ is a superadditive pair on 44 vertices. The full Schläfli pair gives
  54.
- **Lower bound $s^* \ge 10$ (our elementary observation):** if $G$ can be covered by $\alpha(G)$
  cliques, Shannon's (1956) clique-cover argument gives $\Theta(G \sqcup H) = \Theta(G) + \Theta(H)$
  for every $H$. Every graph on at most 4 vertices is perfect, so it has this property, and so
  both graphs of a superadditive pair have at least 5 vertices.
- **Lovász theta obstruction:** $\vartheta$ is additive under $\sqcup$ and multiplicative under
  $\boxtimes$ (Lovász 1979), so a pair with $\Theta(G) = \vartheta(G)$ and $\Theta(H) = \vartheta(H)$
  is never superadditive. At least one graph must have $\Theta < \vartheta$ (for example,
  $C_5 \sqcup K_1$ is additive).
- **Asymptotic spectrum:** Zuiddam (2019) and Bukh and Cox (2019) introduced the fractional Haemers
  bound $\mathcal{H}^{\mathbb{F}} \in \Delta(\mathcal{G})$; $\Delta(\mathcal{G})$ is compact and
  non-trivial (Wigderson and Zuiddam 2023 survey).

## References

- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," IEEE
  Trans. Inf. Theory, 1979.
- N. Alon, "The Shannon capacity of a union," Combinatorica, 1998.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," Combinatorica, 2019.
- A. Wigderson and J. Zuiddam, "Asymptotic spectra: Theory, applications and extensions," survey,
  2023.
