---
id: higher-order-mds-field-size
title: Minimum Field Size of Higher-Order MDS Codes
summary: Higher-order MDS codes behave like generic codes for every collection of a few coordinate subsets at once, which makes them optimal for list decoding. How large a field do they need? Even for dimension 3 and order 3, the known bounds are quadratic and cubic in the length.
status: attempted
category: coding-theory
posed_by: Ron M. Roth; Joshua Brakensiek, Sivakanth Gopi, and Visu Makam
posed_year: 2022
tags: [coding-theory, mds-codes, higher-order-mds, list-decoding, reed-solomon]
lean_status: pending
---

## Statement

Let $\mathbb{F}$ be a field and let $G \in \mathbb{F}^{k \times n}$ be a generator matrix of an
$[n, k]$ linear code, with columns $g_1, \dots, g_n \in \mathbb{F}^k$. For $A \subseteq [n]$ write
$V_A = \operatorname{span}\{g_j : j \in A\} \subseteq \mathbb{F}^k$. Let $Z$ be a $k \times n$ matrix of
independent indeterminates over $\mathbb{F}$ (a *generic* matrix), with column spans $W_A$ over the
field of rational functions. The code is **$\ell$-th order MDS**, written $\mathrm{MDS}(\ell)$, if for
every $\ell$ subsets $A_1, \dots, A_\ell \subseteq [n]$ with $|A_i| \le k$,
$$\dim\big(V_{A_1} \cap \dots \cap V_{A_\ell}\big) = \dim\big(W_{A_1} \cap \dots \cap W_{A_\ell}\big),$$
that is, every such intersection has the dimension it has for a generic matrix. ($\mathrm{MDS}(2)$
is the ordinary MDS property.)

Let $q^*(n, k, \ell)$ be the smallest prime power $q$ for which an $[n, k]_q$ $\mathrm{MDS}(\ell)$ code
exists.

**Problem.** Determine the order of growth of $q^*(n, 3, 3)$ as $n \to \infty$. It is known that
$\Omega(n^2) \le q^*(n, 3, 3) \le O(n^3)$; an answer is a proof that $q^*(n, 3, 3) = \Theta(n^a)$ for an
explicit $a \in [2, 3]$, or more generally matching upper and lower bounds.

## Background

Higher-order MDS codes were introduced independently by Roth (2022) and by Brakensiek, Gopi and
Makam (2023). The notion is tied to list decoding: Brakensiek, Gopi and Makam relate
$\mathrm{MDS}(\ell)$ to list decoding up to the generalized Singleton bound with list size
$\ell - 1$, and used this to show that generic Reed–Solomon codes achieve list-decoding capacity.
The field size needed for these codes is the remaining quantitative question. It is the higher-order
analogue of the length/field-size question in the MDS conjecture (catalog entry `mds-conjecture`),
which concerns order 2.

**Related questions.**
- For constant $\ell \ge 3$ and linear rate $k = Rn$, both the upper and lower bounds on
  $q^*(n, k, \ell)$ are exponential in $k$. Determine the exact exponential base.
- Construct *explicit* (non-random) Reed–Solomon evaluation sets that are $\mathrm{MDS}(\ell)$, or that
  achieve list-decoding capacity, over fields of linear size.

## What is known

- **Generic Reed–Solomon codes are $\mathrm{MDS}(\ell)$ for all $\ell$.** Brakensiek, Gopi and Makam
  (2023) proved this using the GM-MDS theorem (Lovett 2018; Yildiz–Hassibi 2019), resolving the
  Shangguan–Tamo conjecture that random RS codes achieve list-decoding capacity.
- **List-decoding capacity over small fields.** Guo–Zhang (2023) and Alrabiah, Guo, Guruswami, Li and
  Zhang (2023/2025, arXiv:2304.09445) lowered the field size needed for randomly punctured RS codes to
  achieve list-decoding capacity to linear in $n$, with exponential dependence on $1/\varepsilon$.
- **Field size for exact $\mathrm{MDS}(\ell)$.** Roth (2022) and Brakensiek, Dhar and Gopi (2024,
  arXiv:2212.11262) established super-linear lower bounds. For $[n, 3]$ $\mathrm{MDS}(3)$ codes,
  $\Omega(n^2) \le q^* \le O(n^3)$. For linear rate $k = Rn$, both lower and upper bounds are
  exponential in $k$.
- **Explicit dimension-3 constructions.** Pavese and Riet (arXiv:2611.41680) and Feneux, Neri and
  Santonastaso (arXiv:2612.07795) gave new explicit dimension-3 constructions in late 2026
  (preprints).
- **Survey.** Brakensiek and Guruswami (2026, arXiv:2602.22042) survey higher-order MDS codes within
  maximal recoverability.
- **Pitfalls.** Do not conflate *achieving list-decoding capacity*, which randomly punctured RS codes
  do over $O_\varepsilon(n)$-sized fields (Alrabiah–Guo–Guruswami–Li–Zhang 2023/2025), with the full
  combinatorial $\mathrm{MDS}(\ell)$ property, which must hold for all $\ell$-tuples of subsets
  simultaneously.

## References

- R. M. Roth, "Higher-order MDS codes," IEEE Trans. Inf. Theory, 2022.
- J. Brakensiek, S. Gopi and V. Makam, "Generic Reed–Solomon codes achieve list-decoding capacity," Proc. STOC, 2023.
- O. Alrabiah, Z. Guo, V. Guruswami, R. Li and Z. Zhang, "Random Reed–Solomon codes achieve list-decoding capacity with linear-sized alphabets," arXiv:2304.09445, 2023/2025.
- J. Brakensiek, M. Dhar and S. Gopi, "Improved field size bounds for higher order MDS codes," IEEE Trans. Inf. Theory, 2024; arXiv:2212.11262.
- J. Brakensiek and V. Guruswami, "Maximal recoverability: A nexus of coding theory," arXiv:2602.22042, 2026.
- Pavese and Riet, arXiv:2611.41680, 2026.
- Feneux, Neri and Santonastaso, arXiv:2612.07795, 2026.
