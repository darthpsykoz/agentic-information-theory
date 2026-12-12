---
id: shannon-capacity-random-graphs
title: Shannon Capacity of the Random Graph G(n, 1/2)
summary: A typical random graph on n vertices has largest independent set of about 2 log n vertices, while the best general upper bound on its zero-error capacity is of order square root of n. Alon conjectured that the capacity is only of order log n; even sublinear improvements on either side are open.
status: attempted
category: zero-error
posed_by: Noga Alon
posed_year: 1998
tags: [zero-error, shannon-capacity, random-graphs, lovasz-theta, ramsey-theory, strong-product]
lean_status: pending
---

## Statement

For a finite simple graph $G$, let $\alpha$ be the independence number, $G^{\boxtimes k}$ the
$k$-fold strong product, and
$\Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k}$ its Shannon capacity. Let
$G(n, 1/2)$ be the Erdős–Rényi random graph on $n$ vertices, each edge present independently with
probability $1/2$.

**Conjecture (Alon 1998, Conjecture 5.1).** There is an absolute constant $b$ such that
$$
\Pr\bigl[\Theta(G(n, 1/2)) > b \log_2 n\bigr] \longrightarrow 0 \qquad (n \to \infty).
$$

Prove or disprove. With high probability
$(2 - o(1))\log_2 n \le \Theta(G(n, 1/2)) \le (2 + o(1))\sqrt{n}$, so either of the weaker
statements "$\Theta(G(n, 1/2)) = o(\sqrt{n})$ w.h.p." (beating Lovász's $\vartheta$ on random
graphs) or "$\Theta(G(n, 1/2)) = \omega(\log n)$ w.h.p." (beating $\alpha$ by an unbounded factor)
would be significant partial progress.

## Background

Shannon capacity is the zero-error capacity of a channel whose confusability graph is $G$. For
explicit graphs it is known in very few cases, and the standard upper bounds (Lovász's
$\vartheta$, Haemers' minrank) give only polynomial bounds on random graphs. Alon (1998)
posed the random-graph question in his paper on the capacity of a disjoint union, alongside the
question of how small $\Theta(G)\Theta(\bar{G})$ can be; the latter is the catalog entry
`shannon-capacity-complement-product`, where random graphs appear only as a candidate
construction. A positive answer to Alon's conjecture would show that a typical graph and its
complement both have polylogarithmic capacity, answering that entry's question.

**Related question.** Determine the typical order of $\Theta(G(n, 1/2))$: is it polylogarithmic
in $n$, or $n^{\Omega(1)}$?

## What is known

- **Lower bound:** first- and second-moment arguments give $\alpha(G(n, 1/2)) = (2 - o(1))\log_2 n$
  w.h.p., hence $\Theta \ge (2 - o(1))\log_2 n$.
- **Upper bound:** Juhász (1982): Lovász's theta function satisfies
  $\vartheta(G(n, 1/2)) \le (2 + o(1))\sqrt{n}$ w.h.p., so $\Theta = O(\sqrt{n})$.
- **Other bounds and products:** Alon and Orlitsky (1995) and Feige (1995) studied randomized
  graph products and Ramsey graphs, showing that $\alpha(G^{\boxtimes k})$ can jump dramatically
  for specific Ramsey graphs. Per the curated source, Haemers' minrank bound on $G(n, 1/2)$ does
  not beat the $\sqrt{n}$ order.
- **Fixed powers do not help:** for typical $G(n, 1/2)$, $\alpha(G^{\boxtimes 2}) = O((\log n)^2)$
  w.h.p., and $\alpha(G^{\boxtimes k})^{1/k} = O_k(\log n)$ for every fixed $k$ (curated source).
  So any $n^{\Omega(1)}$ lower bound must use powers $k \to \infty$ with $n$.
- **No recent progress:** the catalog entry `shannon-capacity-complement-product` records no
  2020–2026 progress on Alon's conjecture (search of 2026-11-28).

## References

- F. Juhász, "The asymptotic behaviour of Lovász' $\vartheta$ function for random graphs,"
  Combinatorica, 1982.
- N. Alon and A. Orlitsky, "Repeated communication and Ramsey graphs," IEEE Trans. Inf. Theory,
  1995.
- U. Feige, "Randomized graph products, chromatic numbers, and the Lovász $\vartheta$-function,"
  STOC, 1995.
- N. Alon, "The Shannon capacity of a union," Combinatorica, 1998.
