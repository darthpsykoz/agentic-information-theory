---
id: shannon-capacity-odd-cycle-complements
title: Shannon Capacity of the Complements of Odd Cycles, Starting with the Complement of C7
summary: The complement of a long odd cycle has no three mutually non-adjacent vertices, yet its zero-error capacity is slightly above 2. For the complement of the 7-cycle the capacity lies between about 2.031 and 2.110, and how fast the excess over 2 vanishes for longer cycles is unknown.
status: attempted
category: zero-error
posed_by: László Lovász; Tom Bohman and Ron Holzman
posed_year: 1979
tags: [zero-error, shannon-capacity, lovasz-theta, odd-cycles, graph-complements, strong-product]
lean_status: pending
---

## Statement

For a finite simple graph $G$, let $G^{\boxtimes n}$ be its $n$-fold strong product (distinct
tuples are adjacent when every coordinate pair is equal or adjacent), $\alpha$ the independence
number, and
$$
\Theta(G) = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n} = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n}
$$
the Shannon capacity. Let $\bar{C}_{2k+1}$ be the complement of the cycle $C_{2k+1}$, so
$\alpha(\bar{C}_{2k+1}) = \omega(C_{2k+1}) = 2$ for $k \ge 2$. Lovász's theta function gives, by
vertex-transitivity,
$$
\Theta(\bar{C}_{2k+1}) \le \vartheta(\bar{C}_{2k+1}) = \frac{2k+1}{\vartheta(C_{2k+1})}
= 1 + \sec\Bigl(\frac{\pi}{2k+1}\Bigr).
$$

**Problem.** Determine $\Theta(\bar{C}_7)$. Known bounds are
$17^{1/4} \approx 2.03054 \le \Theta(\bar{C}_7) \le 1 + \sec(\pi/7) \approx 2.10992$. An answer
is the exact value with proof. A proof that $\Theta(\bar{C}_7) < \vartheta(\bar{C}_7)$, or any
improvement of either bound, is partial progress.

## Background

Shannon capacity measures the zero-error rate of a channel whose confusability graph is $G$.
Lovász (1979) settled $\Theta(C_5) = \sqrt{5}$; since $\bar{C}_5 \cong C_5$, this also covers
$k = 2$. For $k \ge 3$ the graphs $\bar{C}_{2k+1}$ have independence number 2, and for decades
it was unknown whether their capacity exceeds 2 at all. Bohman and Holzman (2003) showed that it
does, through explicit independent sets in strong powers. The complements of odd cycles are the
minimal graphs whose complement is not bipartite, so they mark exactly where capacity first rises
above 2 (see the catalog entry `shannon-capacity-union-product`, which uses this fact).

This entry differs from `shannon-capacity-c7` and `shannon-capacity-c9`, which ask for the
capacities of the cycles themselves, and from `shannon-capacity-complement-product`, which asks
how small $\Theta(G)\,\Theta(\bar{G})$ can be for general $n$-vertex graphs.

**Related questions.** (i) Determine $\Theta(\bar{C}_{2k+1})$ for every $k \ge 4$. (ii) Determine
the exact asymptotic decay of $\Theta(\bar{C}_{2k+1}) - 2$ as $k \to \infty$: the upper bound
gives $\vartheta(\bar{C}_{2k+1}) - 2 \sim \frac{\pi^2}{2(2k+1)^2}$, while the best lower bound
decays only quasi-polynomially (Zhu 2025).

## What is known

- **$k = 2$:** $\bar{C}_5 \cong C_5$, so $\Theta(\bar{C}_5) = \sqrt{5}$ (Lovász 1979).
- **Upper bound:** Lovász (1979): $\Theta(\bar{C}_{2k+1}) \le \vartheta(\bar{C}_{2k+1})
  = 1 + \sec(\pi/(2k+1))$, giving $\vartheta(\bar{C}_7) \approx 2.10992$ and
  $\vartheta(\bar{C}_{2k+1}) - 2 \sim \frac{\pi^2}{2(2k+1)^2}$.
- **Capacity exceeds 2:** Bohman and Holzman (2003) proved
  $\alpha(\bar{C}_{2k+1}^{\boxtimes 2^{k-1}}) \ge 2^{2^{k-1}} + 1$, so $\Theta(\bar{C}_{2k+1}) > 2$
  for every $k \ge 3$. For $k = 3$: $\alpha(\bar{C}_7^{\boxtimes 4}) \ge 17$, so
  $\Theta(\bar{C}_7) \ge 17^{1/4} \approx 2.03054$. Their bound on $\Theta(\bar{C}_{2k+1}) - 2$
  decays doubly exponentially in $k$. Bohman (2005) proved a related limit theorem for odd cycles.
- **Small powers of $\bar{C}_7$:** $\alpha(\bar{C}_7^{\boxtimes 2}) = 4$ and
  $\alpha(\bar{C}_7^{\boxtimes 3}) = 8$ (the latter verified exhaustively, per the curated
  source), so a gain above 2 first appears at the fourth power.
- **Asymptotic lower bound:** Zhu (2025, Proc. Amer. Math. Soc.) improved the decay of the lower
  bound on $\Theta(\bar{C}_{2k+1}) - 2$ from doubly exponential to quasi-polynomial in $k$. A
  super-polynomial gap to the $\Theta(1/k^2)$ upper bound remains.
- **Unrefereed:** a December 2026 preprint by Tomar reports an independent set of size 35 in
  $\bar{C}_7^{\boxtimes 5}$, which would give $\Theta(\bar{C}_7) \ge 35^{1/5} \approx 2.0362$.
  Not yet verified.
- **Pitfalls.** $\bar{C}_7$ is not isomorphic to $C_7$, so the diagonal argument that settles
  self-complementary vertex-transitive graphs (such as $C_5$ and Paley graphs $P_q$,
  $q \equiv 1 \pmod 4$, where $\{(v, \pi(v))\}$ gives $\alpha(G^{\boxtimes 2}) \ge |V(G)|$ and
  hence $\Theta(G) = \sqrt{|V(G)|}$; Lovász 1979) does not apply.

## References

- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory, 1979.
- T. Bohman and R. Holzman, "A nontrivial lower bound on the Shannon capacities of the
  complements of odd cycles," IEEE Trans. Inf. Theory, 2003.
- T. Bohman, "A limit theorem for the Shannon capacities of odd cycles II," Proc. Amer. Math.
  Soc., 2005.
- Zhu, "Improved lower bounds on the Shannon capacities of complements of odd cycles," Proc.
  Amer. Math. Soc., 2025.
