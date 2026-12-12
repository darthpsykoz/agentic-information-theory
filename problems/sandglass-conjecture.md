---
id: sandglass-conjecture
title: The Sandglass Conjecture for Recovering Pairs of Set Families
summary: Two families of subsets of an n-element set form a recovering pair if each set can be read off from what remains after removing a set of the other family. The sandglass conjecture says the product of the two family sizes is at most 2 to the n; the best bound is about 2.2543 to the n.
status: attempted
category: zero-error
posed_by: Gábor Simonyi; Rudolf Ahlswede and Gábor Simonyi
posed_year: 1994
tags: [zero-error, extremal-combinatorics, set-families, recovering-pairs, cancellative-pairs, entropy-method]
lean_status: pending
---

## Statement

Let $[n] = \{1, \dots, n\}$. A pair $(\mathcal{A}, \mathcal{B})$ of families
$\mathcal{A}, \mathcal{B} \subseteq 2^{[n]}$ is a **recovering pair** (Ahlswede and Simonyi 1994)
if for all $A, A' \in \mathcal{A}$ and $B, B' \in \mathcal{B}$:
$$
A \setminus B = A' \setminus B' \implies A = A', \qquad
B \setminus A = B' \setminus A' \implies B = B'.
$$
Equivalently, replacing every $B$ by its complement $[n] \setminus B$: $A \cap B = A' \cap B'$
implies $A = A'$, and $A \cup B = A' \cup B'$ implies $B = B'$.

**Sandglass Conjecture (Simonyi).** Every recovering pair satisfies
$|\mathcal{A}| \cdot |\mathcal{B}| \le 2^n$.

An answer is a proof for all $n$, or a recovering pair on some $[n]$ with
$|\mathcal{A}| \cdot |\mathcal{B}| > 2^n$.

## Background

Ahlswede and Simonyi (1994) posed the problem in connection with zero-error coding for two-way
and write-unidirectional channels (see also Simonyi 2005). Equality
$|\mathcal{A}||\mathcal{B}| = 2^n$ holds for $\mathcal{A} = 2^S$,
$\mathcal{B} = 2^{[n] \setminus S}$, for any $S \subseteq [n]$.

Holzman and Körner (1995) introduced the weaker notion of **cancellative pairs** and bounded them
by the subadditivity of entropy. For 30 years that bound was also the best one for recovering
pairs, until Mond, Souza and Versteegen (2025) broke the cancellative barrier.

## What is known

- **Tightness:** $|\mathcal{A}||\mathcal{B}| = 2^n$ is attained by $\mathcal{A} = 2^S$,
  $\mathcal{B} = 2^{[n] \setminus S}$ (Ahlswede and Simonyi 1994).
- **Cancellative-pair bound:** Holzman and Körner (1995) proved $|\mathcal{A}||\mathcal{B}| \le
  2.3264^n$ for cancellative pairs, hence for recovering pairs, via subadditivity of entropy.
  Cancellative pairs (studied further by Bollobás and Leader, and by Tolhuizen, per the curated
  source) can be larger than recovering pairs.
- **Beyond cancellative pairs:** Mond, Souza and Versteegen (2025, arXiv:2508.21819) proved
  $|\mathcal{A}||\mathcal{B}| \le 2.2543^n$ for recovering pairs. An exponential gap to the
  conjectured $2^n$ remains.
- **Tensorization:** recovering pairs are closed under direct products, so a single
  finite-$n$ example with $|\mathcal{A}||\mathcal{B}| > 2^n$ would refute the conjecture with
  exponential growth (curated source).
- **Pitfalls.** Do not conflate recovering pairs with cancellative pairs (whose defining
  conditions are weaker and admit larger pairs) or with union-free or cross-intersecting pairs.

## References

- R. Ahlswede and G. Simonyi, "Note on the optimal size of recovering pairs," Discrete Math.,
  1994.
- R. Holzman and J. Körner, "Cancellative pairs of families of sets," European J. Combin., 1995.
- G. Simonyi, "On write-unidirectional memory codes," IEEE Trans. Inf. Theory, 2005.
- B. Mond, V. Souza, and L. Versteegen, "The sandglass conjecture beyond cancellative pairs,"
  arXiv:2508.21819, 2025.
