---
id: non-grs-mds-codes
title: Classification and Maximum Length of Non-Reed–Solomon MDS Codes
summary: Reed–Solomon codes are the standard optimal (MDS) codes. How long can an MDS code be without being equivalent to a Reed–Solomon code? Over fields of odd order, is every MDS code of the maximal length q + 1 a Reed–Solomon code, apart from one known sporadic example?
status: attempted
category: coding-theory
posed_by: Beniamino Segre
posed_year: 1955
tags: [coding-theory, mds-codes, reed-solomon, finite-geometry, arcs, normal-rational-curve]
lean_status: pending
---

## Statement

Let $\mathbb{F}_q$ be a finite field of order $q$. A linear $[n, k, n - k + 1]_q$ code is **MDS**. For distinct
$\alpha_1, \dots, \alpha_n \in \mathbb{F}_q \cup \{\infty\}$ and nonzero $v_1, \dots, v_n \in \mathbb{F}_q$, the **generalized Reed–Solomon (GRS)
code** is
$$\mathrm{GRS}_k(\alpha, v) = \{(v_1 f(\alpha_1), \dots, v_n f(\alpha_n)) : f \in \mathbb{F}_q[x],\ \deg f < k\},$$
where $f(\infty)$ means the coefficient of $x^{k-1}$; it is an $[n, k]_q$ MDS code for every $n \le q + 1$. Two codes are
**equivalent** if one is obtained from the other by permuting coordinates and multiplying coordinates by nonzero scalars.
Geometrically, an $[n, k]_q$ MDS code with $k \ge 2$ is an $n$-arc in $\mathrm{PG}(k - 1, q)$, and a GRS code of length $q + 1$ is a
normal rational curve.

**Problem.** Let $q$ be an odd prime power and $4 \le k \le q - 3$. Prove or disprove: every linear $[q + 1, k]_q$ MDS code is
equivalent to a GRS code, except when $(q, k) = (9, 5)$. Equivalently, every $(q + 1)$-arc in $\mathrm{PG}(k - 1, q)$ is a normal
rational curve, except for the Glynn arc in $\mathrm{PG}(4, 9)$ and the arcs projectively equivalent to it.

## Background

GRS codes are the canonical MDS codes and underlie most algebraic decoding. Whether the MDS property forces the GRS
structure is a rigidity question going back to Segre's 1955 work on arcs, where he proved that every oval in
$\mathrm{PG}(2, q)$, $q$ odd, is a conic. Non-GRS MDS codes are of interest because they resist structural attacks on
code-based cryptosystems and give new decoding problems. This entry asks for classification; the maximum length of MDS
codes is the catalog entry `mds-conjecture`. Any MDS code longer than $q + 1$ is automatically non-GRS, so the two
questions meet only at the exceptional lengths.

**Related questions.**
- For $q = p^m$ with $m \ge 2$ and $4 \le k \le q - 4$, determine $n_{\mathrm{non\text{-}GRS}}(k, q)$, the largest length $n$ of an
  $[n, k]_q$ MDS code with $3 \le k \le n - 3$ that is not equivalent to a GRS code. Known constructions reach about
  $q/2 + O(1)$ in general, while rigidity theorems bound it by about $q - \sqrt q$.
- Classify all $[q + 1, k]_q$ MDS codes over non-prime fields, including even $q$.

## What is known

- **Planar case.** For $q$ odd, every $(q + 1)$-arc in $\mathrm{PG}(2, q)$ is a conic (Segre 1955), so every $[q + 1, 3]_q$ MDS code is
  GRS, and by duality so is every $[q + 1, q - 2]_q$ MDS code.
- **Prime fields.** Over $\mathbb{F}_p$, Ball (2012) proved the MDS conjecture ($n \le p + 1$) and the uniqueness of GRS codes at length
  $p + 1$ for $k \le p$ (source entry).
- **Non-prime fields.** Ball and De Beule (2012) extended the MDS conjecture bounds over $\mathbb{F}_q$, $q = p^m$, to $k \le 2p - 2$; rigidity
  theorems of Segre, Storme, and Ball–Lavrauw show that long arcs extend to normal rational curves (source entry; survey in
  Ball–Lavrauw 2019). These give upper bounds of about $q - \sqrt q$ on $n_{\mathrm{non\text{-}GRS}}(k, q)$.
- **Non-GRS constructions.** Over non-prime fields, non-GRS MDS codes exist of length up to $q + 2$: for $q$ even and $k = 3$ via
  hyperovals, and Glynn (1986) gave a non-GRS $[10, 5, 6]_9$ code, of length $q + 1$. Roth and Lempel (1989) constructed non-GRS
  MDS codes via Cauchy matrices, and Beelen, Puchinger and Rosenkilde (2018) constructed twisted Reed–Solomon codes giving
  non-GRS MDS codes of length up to about $q/2$ (source entry).
- **Open.** For $q = p^m$, $m \ge 2$, and $4 \le k \le q - 4$, the exact value of $n_{\mathrm{non\text{-}GRS}}(k, q)$ (between about $q/2 + O(1)$
  and about $q - \sqrt q$), and whether every $[q + 1, k]_q$ MDS code with $4 \le k \le q - 3$ is GRS for odd $q$ (source entry).
- **Pitfalls.** The Glynn $[10, 5, 6]_9$ code has length $q + 1$ and is not GRS, and for even $q$ hyperoval codes with $k = 3$ have
  length $q + 2$. So GRS uniqueness at length $q + 1$ fails for small non-prime $q$, and the Statement must exclude these cases
  (source entry).

## References

- B. Segre, "Ovals in a finite projective plane," Canadian J. Math., 1955.
- D. G. Glynn, "The non-classical 10-arc of PG(4, 9)," Discrete Math., 1986.
- R. M. Roth and A. Lempel, "On MDS codes via Cauchy matrices," IEEE Trans. Inf. Theory, 1989.
- S. Ball, "On sets of vectors of a finite vector space in which every subset of basis size is a basis," J. Eur. Math. Soc., 2012.
- S. Ball and J. De Beule, "On sets of vectors of a finite vector space in which every subset of basis size is a basis II," Des. Codes Cryptogr., 2012.
- P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed–Solomon codes," IEEE Trans. Inf. Theory, 2018.
- S. Ball and M. Lavrauw, "Arcs in finite projective spaces," EMS Surv. Math. Sci., 2019.
