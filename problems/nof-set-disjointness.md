---
id: nof-set-disjointness
title: Randomized Number-on-Forehead Communication Complexity of Set Disjointness for Three or More Players
summary: Three or more players each see everyone's input except their own and must decide whether all their sets share a common element. For two players the cost is linear in the universe size. Already for three players the best lower and upper bounds are polynomially far apart.
status: attempted
category: source-coding
posed_by: folklore (multiparty communication complexity)
posed_year: 1994
tags: [communication-complexity, multiparty, number-on-forehead, set-disjointness, lower-bounds]
lean_status: pending
---

## Statement

Let $k \ge 3$ and $n \ge 1$. In the **number-on-forehead (NOF)** model, $k$ players receive
subsets $S_1, \dots, S_k \subseteq [n]$; player $i$ sees every $S_j$ with $j \ne i$ but not
$S_i$. The players communicate by writing bits on a shared blackboard, using public
randomness, and must decide whether
$$\mathrm{DISJ}_{n,k}(S_1, \dots, S_k) = \mathbf{1}\Big[\bigcap_{i=1}^k S_i = \emptyset\Big].$$
Let $R(\mathrm{DISJ}_{n,k})$ be the least worst-case number of blackboard bits of a protocol
that is correct on every input with probability at least $2/3$.

**Problem.** Determine $R(\mathrm{DISJ}_{n,3})$ up to polylogarithmic factors in $n$. In
particular, decide whether $R(\mathrm{DISJ}_{n,3}) = n^{1 - o(1)}$, or exhibit a protocol
using $n^{1 - \Omega(1)}$ bits.

## Background

Set disjointness is the central problem of two-party communication complexity, and its
$\Theta(n)$ randomized complexity underlies lower bounds for streaming, data structures and
proof complexity. In the NOF model the inputs overlap heavily, which makes lower bounds hard
and gives NOF lower bounds their power: lower bounds for explicit functions against
$\mathrm{polylog}(n)$ players would give circuit lower bounds for $\mathrm{ACC}^0$ via the
simulation of Beigel and Tarui. Disjointness itself cannot be used for this, because the
Grolmusz protocol below becomes polylogarithmic once $k \approx \log n$. Within the
range where disjointness is hard, the exact dependence on $n$ and $k$ is unknown.

**Related questions.** Determine $R(\mathrm{DISJ}_{n,k})$ as a function of both $n$ and $k$
for $3 \le k \le O(\log n)$; determine the deterministic NOF complexity.

## What is known

- **Two players:** $R(\mathrm{DISJ}_{n,2}) = \Theta(n)$ (Kalyanasundaram and Schnitger 1992;
  Razborov 1992).
- **Upper bound:** Grolmusz (1994), building on Beigel and Tarui, gave
  $O\big(k \cdot \frac{n}{2^k} \log n\big)$, beating the trivial $O(n)$ exponentially in $k$.
- **Lower bounds:** Lee and Shraibman (2009) and Chattopadhyay and Ada (2008) broke the
  logarithmic barrier with $\Omega(n^{1/(k+1)}/2^{2k})$ via multiparty discrepancy and
  factorization norms. Sherstov (STOC 2012; SIAM J. Comput. 2016) improved this to
  $\Omega\big((n/4^k)^{1/4}\big)$, which is non-trivial only for $k \ll \log n$.
- **Possible stronger lower bound (not checked here).** Sherstov's later directional-derivative
  method ("Communication lower bounds using directional derivatives") is, to our recollection,
  credited with $\Omega\big(\sqrt{n}/(2^k k)\big)$. If so, the $k = 3$ gap is between
  $\sqrt{n}$ and $n$ rather than $n^{1/4}$ and $n$. Check this before relying on it.
- **Open:** even for $k = 3$, a polynomial gap separates the best lower bound from the
  $O(n)$ upper bound (Sherstov 2016; Rao and Yehudayoff 2020, Ch. 8).
- **Pitfalls.** In the number-in-hand model multiparty disjointness is solved
  ($\Theta(n/k)$); the NOF model is different. Any lower bound that loses a factor $2^{-k}$ or
  $4^{-k}$ becomes trivial before $k = \log n$.

## References

- T. Lee and A. Shraibman, "Disjointness is hard in the multiparty number-on-the-forehead
  model," Comput. Complexity, 2009.
- A. Chattopadhyay and A. Ada, "Multiparty communication complexity of disjointness," ECCC,
  2008.
- A. A. Sherstov, "The multiparty communication complexity of set disjointness," SIAM J.
  Comput., 2016.
- A. Rao and A. Yehudayoff, Communication Complexity, Cambridge Univ. Press, 2020, Ch. 8.
