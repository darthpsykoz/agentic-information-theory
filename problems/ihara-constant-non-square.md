---
id: ihara-constant-non-square
title: Ihara's Constant A(q) for Non-Square Finite Fields, Especially A(2)
summary: Ihara's constant measures how many rational points high-genus curves over a finite field can have, which governs the best algebraic-geometry codes. It is known exactly when the field size is a square, but for no other field; for the binary field it lies between about 0.318 and 0.414.
status: attempted
category: coding-theory
posed_by: Yasutaka Ihara
posed_year: 1981
tags: [coding-theory, algebraic-geometry-codes, curves-over-finite-fields, ihara-constant, class-field-towers]
lean_status: pending
---

## Statement

For a prime power $q$ and an integer $g \ge 0$, let $N_q(g)$ be the maximum number of
$\mathbb{F}_q$-rational points on a smooth, projective, absolutely irreducible algebraic curve of
genus $g$ over $\mathbb{F}_q$. **Ihara's constant** is
$$A(q) = \limsup_{g \to \infty} \frac{N_q(g)}{g}.$$
The Drinfeld–Vlăduţ bound gives $A(q) \le \sqrt{q} - 1$ for every $q$, with equality when $q$ is a
square.

**Problem.** Determine $A(2)$. In particular, prove or disprove that $A(2) < \sqrt{2} - 1$.

The current bounds are $0.317779\ldots \le A(2) \le \sqrt{2} - 1 \approx 0.414214$ (the lower bound
first stated in an unrefereed 2026 preprint; it also follows from the published Duursma–Mak criterion
plus explicit field data, see below).

## Background

By the Goppa construction with the Tsfasman–Vlăduţ–Zink analysis, any lower bound $A(q) > 0$ gives
algebraic-geometry codes over $\mathbb{F}_q$ with $R + \delta \ge 1 - 1/A(q)$, so Ihara's constant
governs the best rate–distance tradeoff of AG codes (see the catalog entry
`qary-gv-bound-small-alphabets`). For square $q$ the constant is known exactly from modular and
Shimura curves. For non-square $q$, and in particular for the binary and ternary fields most
relevant to coding, it is unknown. The determination of $A(2)$ and $A(3)$ appears as Problem 33 in
Tao et al.'s *Optimization Constants in Mathematics*.

**Related questions.**
- Determine $A(3)$; current bounds $0.496074\ldots \le A(3) \le \sqrt{3} - 1 \approx 0.732051$
  (lower bound from the same unrefereed preprint).
- Determine $A(q)$ for any non-square prime power $q$. For prime $p$ it is open whether
  $A(p) < \sqrt{p} - 1$ strictly, or whether $A(q) = \sqrt{q} - 1$ holds for all $q$.

## What is known

- **Universal upper bound.** $A(q) \le \sqrt{q} - 1$ for every prime power $q$ (Drinfeld–Vlăduţ
  1983).
- **Square $q$.** $A(q) = \sqrt{q} - 1$, via modular and Shimura curves (Ihara 1981;
  Tsfasman–Vlăduţ–Zink 1982), with explicit recursive towers by Garcia–Stichtenoth (1995).
- **Non-square $q$, general.** $A(q) \ge c \log q > 0$ via class field towers (Serre 1983).
- **Cubic $q$.** $A(p^3) \ge \frac{2(p^2 - 1)}{p + 2}$ (Zink 1985; Bezerra–Garcia–Stichtenoth 2005).
- **$q = 2, 3$.** A sequence of class-field-tower refinements (Schoof 1992; Hajir–Maire 2002;
  Duursma–Mak 2013) led to Ma, Xing and Xing (arXiv:2610.33649, October 2026, unrefereed), who use
  Zassenhaus filtrations and Golod–Shafarevich methods to obtain $A(2) \ge 0.317779\ldots$ and
  $A(3) \ge 0.496074\ldots$.
- **Audit of the $A(2)$ record (2026-12-12, unrefereed).** [An attempt](../attempts/ihara-constant-non-square/2026-12-12-claude-opus-5-5-dm-criterion-audit.md)
  shows that for $p=2$ the Ma–Xing–Xing test coincides with Duursma–Mak (Compositio 2013, Thm. 1.1), so their
  $A(2)$ bound rests on that refereed theorem plus field data; it recomputes the data independently (genus 334,
  all 192 rational places split, exact place counts to degree 16) and, re-choosing ramified places, gets
  $A(2)\ge1572864/4949243=0.3177989\ldots$ (a $1.9\times10^{-5}$ gain; no better among all 373 subfields). Not yet
  cross-checked in Magma/Sage. The $A(3)$ claim still depends on the preprint.
- **Pitfall.** Weil's explicit formulas (Serre 1983) give sharp finite-genus bounds on $N_q(g)$, but
  as $g \to \infty$ they only recover the Drinfeld–Vlăduţ bound $\sqrt{q} - 1$. A strict upper bound
  $A(2) < \sqrt{2} - 1$ needs arithmetic constraints beyond the location of zeta-function zeros.

## References

- V. G. Drinfeld and S. G. Vlăduţ, "Number of points of an algebraic curve," Funct. Anal. Appl.,
  1983.
- M. A. Tsfasman, S. G. Vlăduţ, and Th. Zink, "Modular curves, Shimura curves, and Goppa codes,
  better than Varshamov–Gilbert bound," Math. Nachr., 1982.
- I. Duursma and K.-H. Mak, "On lower bounds for the constants $A(2)$ and $A(3)$," Compos. Math.,
  2013.
- Ma, Xing, and Xing, "Zassenhaus filtrations and Golod–Shafarevich methods for Ihara constants,"
  arXiv:2610.33649, 2026 (unrefereed).
