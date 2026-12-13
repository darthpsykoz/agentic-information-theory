---
id: graph-entropy-splitting-deficit
title: Graph Entropy Splitting Deficit of Imperfect Graphs
summary: The maximum excess in Körner's entropy splitting identity for an odd cycle of length m is log₂(m/(m−1)). Published imperfection-ratio results give this value and a zero, unattained infimum over imperfect graphs. Exact deficits for general Kneser graphs remain open.
status: solved-externally
category: zero-error
posed_by: Imre Csiszár, János Körner, László Lovász, Katalin Marton, and Gábor Simonyi (perfect-graph characterization)
posed_year: 1990
tags: [zero-error, graph-entropy, perfect-graphs, entropy-splitting, odd-cycles]
lean_status: pending
---

## Statement

Let $G = (V, E)$ be a finite simple graph with complement $\bar G$, and let $P$ be a probability
distribution on $V$. **Körner's graph entropy** is
$$H(G, P) = \min_{X \in W \in \Gamma(G)} I(X; W),$$
where $X \sim P$, $\Gamma(G)$ is the family of independent sets of $G$, and the minimum is over
all joint distributions of $(X, W)$ with $W$ taking values in $\Gamma(G)$ and $X \in W$ almost
surely. Logarithms are to base 2. Define the **entropy splitting deficit**
$$\Delta(G) = \max_{P} \bigl[ H(G, P) + H(\bar G, P) - H(P) \bigr],$$
the maximum over all probability distributions $P$ on $V$. It satisfies $\Delta(G) \ge 0$, and
$\Delta(G) = 0$ if and only if $G$ is perfect (Csiszár, Körner, Lovász, Marton and Simonyi 1990).

**Problem.** Determine $\Delta(C_{2k+1})$ exactly for every odd cycle $C_{2k+1}$, $k \ge 2$
(starting with the pentagon $C_5$), and determine
$$\delta^* = \inf\{\Delta(G) : G \text{ a finite imperfect graph}\}.$$
In particular, decide whether $\delta^* > 0$. An answer is a closed form (or an explicitly
computable expression) for $\Delta(C_{2k+1})$ together with the value of $\delta^*$.

## Resolution

Simonyi's imperfection-ratio identity gives $\Delta(G)=\log_2\operatorname{imp}(G)$.
Every odd cycle of length at least five is minimally imperfect, so Gerke and
McDiarmid's Proposition 3.2 gives $\Delta(C_{2k+1})=\log_2((2k+1)/(2k))$.
These values tend to zero, while the perfect-graph characterization gives
$\Delta(G)>0$ for every finite imperfect graph. Hence $\delta^*=0$ and is
unattained. The [two earlier attempts](../attempts/graph-entropy-splitting-deficit/)
also prove that the uniform law uniquely maximizes the odd-cycle deficit.

## Background

Körner (1973) introduced graph entropy to measure the rate of a source whose letters may be
confused according to a graph. Its splitting behaviour was characterized by Csiszár, Körner,
Lovász, Marton and Simonyi (1990): $H(G, P) + H(\bar G, P) = H(P)$ holds for every $P$ exactly
when $G$ is perfect. The deficit $\Delta(G)$ therefore measures how far an imperfect graph is
from splitting the entropy of a source, a quantitative form of "near-perfection".

The catalog entry `graph-entropy-subadditivity` treats a different question, the subadditivity
of *complementary* graph entropy under graph union; the present problem concerns Körner's graph
entropy and its splitting between a graph and its complement.

*Reduction to odd cycles (elementary observation, not from the source; not formalized).* If $P$ is
supported on $S \subseteq V$, then $H(G, P) = H(G[S], P)$: an optimal $W$ may be replaced by
$W \cap S$ without increasing $I(X; W)$. Hence $\Delta(G) \ge \Delta(G[S])$ for every induced
subgraph, and $\Delta(\bar G) = \Delta(G)$ by definition. By the Strong Perfect Graph Theorem,
every imperfect graph contains an induced odd hole $C_{2k+1}$ ($k \ge 2$) or its complement, so
$\delta^* = \inf_{k \ge 2} \Delta(C_{2k+1})$. For the uniform distribution the vertex-transitive
formula below gives $\log_2\frac{2k+1}{k} + \log_2\frac{2k+1}{2} - \log_2(2k+1)
= \log_2\frac{2k+1}{2k}$, which attains the value above.

**Related questions (from the source).**
- Sharp universal lower and upper bounds on $\Delta(G)$ for other imperfect families, such as
  Kneser graphs $KG(n, k)$, and the graph entropy of these families under non-uniform $P$.
- Characterize the imperfect graphs that minimize $\Delta(G) > 0$.
- The typical value of $H(G(n, 1/2), \mathrm{Unif})$ for Erdős–Rényi random graphs, in particular
  the exact $O(1)$ term of $H(G(n, 1/2), \mathrm{Unif}) - \log_2\bigl(n/(2\log_2 n)\bigr)$.

## What is known

- **Perfect-graph characterization:** $\Delta(G) = 0$ (entropy splits for every $P$) if and only
  if $G$ is perfect (Csiszár, Körner, Lovász, Marton and Simonyi 1990). The inequality
  $H(G, P) + H(\bar G, P) \ge H(P)$, which gives $\Delta(G) \ge 0$, holds for all graphs
  (Simonyi 1995 survey).
- **Vertex-transitive graphs, uniform distribution:** $H(G, \mathrm{Unif}) = \log_2(|V(G)|/\alpha(G))$
  for vertex-transitive $G$. This gives the uniform graph entropy of odd cycles $C_{2k+1}$ and of
  Kneser graphs; for *non-uniform* $P$ on Kneser or other imperfect graphs no closed forms are
  known (source; Simonyi 1995).
- **Random graphs:** for $G \sim G(n, 1/2)$, Jensen's inequality and a proper coloring
  give $\log_2(n/\alpha(G)) \le H(G,\mathrm{Unif}) \le \log_2\chi(G)$.
  The first-moment bound on independent sets and Bollobás's chromatic-number
  asymptotic then give $H(G,\mathrm{Unif})=\log_2(n/(2\log_2 n))+o(1)$ with
  high probability.
- **Kneser graphs:** for $s=\min(k,n/k)\to\infty$,
  [the Kneser-graph attempt](../attempts/graph-entropy-splitting-deficit/2026-12-13-codex-scheduled.md)
  proves $\log_2 s-\log_2\log_2 s-O(1)\le\Delta(KG(n,k))\le\log_2 s$ and gives
  exact finite lower-bound certificates. Exact values beyond the known families
  remain open.
- **Complexity:** computing $H(G, P)$ is NP-hard in general; it is closely tied to the
  vertex-packing polytope $\mathrm{VP}(G)$ (source; Simonyi 1995).
- **Pitfalls:** do not re-prove subadditivity $H(F \cup G, P) \le H(F, P) + H(G, P)$ (Körner 1986)
  or perfect-graph splitting (CKLMS 1990). The formula $H(G, \mathrm{Unif}) = \log_2(|V|/\alpha(G))$
  holds *only* for vertex-transitive graphs (source).

## References

- J. Körner, "Coding of an information source having ambiguous alphabet and the entropy of
  graphs," Trans. 6th Prague Conf. Inf. Theory, 1973.
- I. Csiszár, J. Körner, L. Lovász, K. Marton, and G. Simonyi, "Entropy splitting for
  antiblocking corners and perfect graphs," Combinatorica, 1990.
- G. Simonyi, "Graph entropy: a survey," DIMACS Ser. Discrete Math. Theor. Comput. Sci., 1995.
- G. Simonyi, [“Perfect graphs and graph entropy. An updated survey”](https://www.renyi.hu/~simonyi/perfhgp.pdf),
  in *Perfect Graphs*, 2001, Theorem 6.
- S. Gerke and C. McDiarmid, [“Graph imperfection”](https://doi.org/10.1006/jctb.2001.2042),
  *J. Combin. Theory Ser. B*, 2001, Proposition 3.2.
- B. Bollobás, [“The chromatic number of random graphs”](https://doi.org/10.1007/BF02122551),
  *Combinatorica*, 1988.
