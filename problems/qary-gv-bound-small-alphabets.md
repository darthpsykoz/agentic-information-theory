---
id: qary-gv-bound-small-alphabets
title: Smallest Alphabet Size for Beating the q-ary Gilbert–Varshamov Bound
summary: Algebraic-geometry codes beat the classical Gilbert–Varshamov rate guarantee over alphabets of 46 or more symbols. For every alphabet of 3 to 45 symbols it is unknown whether any code family does better. What is the smallest alphabet where the bound fails to be optimal?
status: attempted
category: coding-theory
posed_by: folklore after Tsfasman, Vlăduţ and Zink
posed_year: 1982
tags: [coding-theory, gilbert-varshamov-bound, algebraic-geometry-codes, asymptotic-bounds, rate-distance-tradeoff]
lean_status: pending
---

## Statement

For integers $q \ge 2$, $n \ge 1$ and $1 \le d \le n$, let $A_q(n, d)$ be the largest size of a code
$C \subseteq \{0, 1, \dots, q-1\}^n$ (not necessarily linear) with minimum Hamming distance at least
$d$. For $0 < \delta < 1 - 1/q$ let
$$\alpha_q(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_q A_q(n, \lfloor \delta n \rfloor),$$
and let $H_q(\delta) = \delta \log_q (q-1) - \delta \log_q \delta - (1-\delta) \log_q (1-\delta)$ be the
$q$-ary entropy function. The Gilbert–Varshamov bound states
$\alpha_q(\delta) \ge R_{\mathrm{GV},q}(\delta) = 1 - H_q(\delta)$ for all such $\delta$. Say that
**GV is beaten at $q$** if $\alpha_q(\delta) > 1 - H_q(\delta)$ for some $\delta \in (0, 1 - 1/q)$.

**Problem.** Determine
$$q^* = \min\{q \ge 3 : \text{GV is beaten at } q\}.$$
It is known that $q^* \le 46$. Equivalently: for which $q \in \{3, 4, \dots, 45\}$, if any, is the
$q$-ary Gilbert–Varshamov bound beaten? A construction beating GV at some $q \le 45$, or a proof that
GV is not beaten at some specific $q \le 45$, would be major progress.

## Background

Tsfasman, Vlăduţ and Zink (1982) showed that algebraic-geometry codes from modular and Shimura
curves beat the Gilbert–Varshamov bound for square prime powers $q \ge 49$. This was the first
time any explicit or random construction improved on GV in any alphabet, and it remains one of the
landmark results of coding theory. Later constructions brought the threshold down to $46$, but for
small alphabets the Gilbert–Varshamov bound is still the best known lower bound on
$\alpha_q(\delta)$. The binary case $q = 2$ is the catalog entry `gilbert-varshamov-binary`; this
entry concerns $q \ge 3$.

**Related questions.**
- Determine $\alpha_q(\delta)$ exactly for any $q \ge 3$ and any $\delta \in (0, 1 - 1/q)$.
- For $q \ge 49$, close the gap between $\max\{R_{\mathrm{GV},q}, R_{\mathrm{TVZ},q}\}$ and the
  $q$-ary linear-programming upper bound.

## What is known

- **Square prime powers.** $\alpha_q(\delta) \ge 1 - \delta - \frac{1}{\sqrt{q} - 1}$ for square prime
  powers $q$, which beats GV on an interval of $\delta$ for every square $q \ge 49$
  (Tsfasman–Vlăduţ–Zink 1982). Explicit curve towers attaining the Drinfeld–Vlăduţ bound give the
  same codes (Garcia–Stichtenoth 1995).
- **Every $q \ge 46$.** Zinoviev and Litsyn (1985) combined AG codes with alphabet reduction to
  beat GV at a tangent point for every integer $q \ge 46$, including the prime $q = 47$ and the
  non-prime-powers $q = 46, 48$ (as summarized in Liang 2024).
- **Non-square prime powers.** Curve towers over non-prime fields beat GV for $q = p^{2m+1}$, for
  example $q = 2^7 = 128$, $q = 3^5 = 243$, and cubic $q = p^3 \ge 7^3 = 343$
  (Bassa–Beelen–Garcia–Stichtenoth 2014).
- **All but finitely many integers.** Liang (arXiv:2403.08727, 2024) showed that the $q$-ary GV
  bound can be beaten for all but finitely many integers $q$, primes included, using Lenstra's
  number-field codes.
- **Low rate.** Maeda and Kondo (arXiv:2611.16179, 2026) analyzed low-rate GV asymptotics of
  concatenated AG codes.
- **Nonlinear constructions.** Xing (2003) beat GV with nonlinear AG-based constructions at large
  $q$.
- **Upper bounds.** The $q$-ary MRRW / Delsarte linear-programming bounds and the Aaltonen (1990)
  bound, with 2026 moving-subspace and classical–quantum refinements.
- **Limits of pure AG codes.** By the Drinfeld–Vlăduţ bound, Ihara's constant satisfies
  $A(q) \le \sqrt{q} - 1$, so pure AG codes cannot beat $1 - \delta - \frac{1}{\sqrt{q} - 1}$; going
  beyond TVZ needs non-AG, concatenated or nonlinear methods (see the catalog entry
  `ihara-constant-non-square` for $A(q)$).
- **Pitfall.** Do not claim that $q = 46, 47, 48$ are open: Zinoviev–Litsyn (1985) already beat GV
  for every $q \ge 46$.

## References

- M. A. Tsfasman, S. G. Vlăduţ, and Th. Zink, "Modular curves, Shimura curves, and Goppa codes,
  better than Varshamov–Gilbert bound," Math. Nachr., 1982.
- A. Garcia and H. Stichtenoth, "A tower of Artin–Schreier extensions of function fields attaining
  the Drinfeld–Vlăduţ bound," Invent. Math., 1995.
- A. Bassa, P. Beelen, A. Garcia, and H. Stichtenoth, "Towers of function fields over non-prime
  finite fields," Mosc. Math. J., 2014.
- M. Aaltonen, "A new upper bound on nonbinary block codes," Discrete Math., 1990.
- Liang, "The $q$-ary Gilbert–Varshamov bound can be improved for all but finitely many positive
  integers $q$," arXiv:2403.08727, 2024.
- Maeda and Kondo, "Concatenated codes with one inner code: Low-rate Gilbert–Varshamov asymptotics
  from algebraic-geometric codes," arXiv:2611.16179, 2026.
