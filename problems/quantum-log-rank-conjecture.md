---
id: quantum-log-rank-conjecture
title: The Quantum Log-Rank Conjecture and Quantum–Classical Separations for Total Functions
summary: Is the quantum communication cost of every two-party Boolean function bounded by a polynomial in the logarithm of the rank of its communication matrix? The best general bound is about the square root of the rank. Related 2026 preprints separate quantum and classical communication for total functions.
status: attempted
category: quantum-info
posed_by: folklore (quantum analogue of the Lovász–Saks log-rank conjecture)
posed_year: 2002
tags: [quantum-info, communication-complexity, log-rank, entanglement, quantum-classical-separation]
lean_status: pending
---

## Statement

Let $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ be a **total** Boolean function, let
$M_f = (f(x,y))_{x,y}$ be its communication matrix, and let $r = \mathrm{rank}_{\mathbb{R}}(M_f)$.
Let $Q^*(f)$ be the bounded-error quantum communication complexity of $f$ with unlimited prior
entanglement: the least worst-case number of qubits exchanged by a two-party quantum protocol,
with shared entangled state, that outputs $f(x,y)$ with probability at least $2/3$ on every
input.

**Quantum Log-Rank Conjecture (prove or disprove).** There are constants $c, C > 0$ such that
for every $n$ and every total Boolean $f$ with $r \ge 2$,
$$Q^*(f) \le C\,(\log_2 r)^c.$$
A disproof is a family of total Boolean functions with $Q^*(f) = (\log r)^{\omega(1)}$.

## Background

The Lovász–Saks log-rank conjecture asserts that the *deterministic* communication complexity
of a total Boolean function is polylogarithmic in the rank of its matrix (see the catalog entry
`log-rank-conjecture`). Since $Q^*(f)$ never exceeds the deterministic complexity, the quantum
log-rank conjecture is implied by the classical one; it is the weaker statement, so a
counterexample would be a strong result and a proof might be easier to find. The randomized
analogue in terms of approximate rank is false (Chattopadhyay, Mande and Sherif 2019).

The question sits next to a second one that has recently moved: how large can the gap between
randomized and quantum communication be for total functions? For partial functions exponential
separations have long been known. In August–September 2026 two preprints reported large
separations for total functions as well.

**Related questions.** (i) Determine the largest possible separation between the randomized
complexity $R(f)$ and the quantum complexity $Q(f)$ (without entanglement) for total Boolean
functions; in particular, is $R(f) = \Omega(n)$ with $Q(f) = O(\log n)$ attainable? (ii) Does the
answer differ between total Boolean and total non-Boolean functions? (iii) The optimal exponent
$c$ if the conjecture holds.

## What is known

- **Upper bound in terms of rank:** no upper bound better than $O(\sqrt{r})$ is known for
  $Q^*(f)$; this comes from Lovett's deterministic bound $D(f) = O(\sqrt{r}\,\mathrm{polylog}\, r)$-type
  results (Lovett), since $Q^*(f)$ is at most the deterministic complexity.
- **Approximate rank fails:** Chattopadhyay, Mande and Sherif (2019) disproved the
  log-approximate-rank conjecture for both randomized and quantum communication. The quantum
  log-rank conjecture for exact rank remains open.
- **Partial functions:** Raz (1999) and Gavinsky (2008) proved exponential separations
  $R(f) = 2^{\Omega(Q(f))}$.
- **Total functions, classical results:** separations grew from quadratic
  ($R(\mathrm{DISJ}) = \Theta(n)$ against $Q(\mathrm{DISJ}) = \Theta(\sqrt{n})$, Buhrman, Cleve and
  Wigderson 1998) to super-quadratic cheat-sheet separations (Ambainis et al. 2016).
- **Total functions, 2026 preprints (pending peer review):** Gavinsky (2026,
  arXiv:2608.18784) refuted polynomial equivalence of $R$ and $Q$ for total functions, via a
  polylogarithmic two-message quantum protocol for a function that needs polynomial randomized
  communication. Le Gall (2026, arXiv:2609.16726) strengthened this to $\mathrm{polylog}(n)$
  quantum against $\tilde\Omega(\sqrt{n})$ randomized communication.
- **Pitfalls.** Do not state polynomial equivalence $R(f) = \mathrm{poly}(Q(f))$ for total
  functions as open without citing the 2026 separation preprints. Do not state the
  log-approximate-rank conjecture as open; it was refuted in 2019. Note that bounded-error
  complexity is not bounded *below* by $\log r$: equality has rank $2^n$ but constant
  public-coin randomized complexity, so the conjecture is only an upper-bound question.

## References

- R. de Wolf, "Quantum communication and complexity," Theor. Comput. Sci., 2002.
- T. Lee and A. Shraibman, "Lower bounds in communication complexity," Found. Trends Theor.
  Comput. Sci., 2009.
- A. Chattopadhyay, N. S. Mande, and S. Sherif, "The log-approximate-rank conjecture is false,"
  STOC, 2019.
- D. Gavinsky, arXiv:2608.18784, 2026 (unrefereed).
- F. Le Gall, "Improved separations between quantum and classical communication complexity of
  total functions," arXiv:2609.16726, 2026 (unrefereed).
