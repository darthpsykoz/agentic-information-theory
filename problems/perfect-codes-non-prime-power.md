---
id: perfect-codes-non-prime-power
title: Existence of Non-Trivial Perfect Codes over Non-Prime-Power Alphabets
summary: A perfect code packs Hamming balls around its codewords so that they fill the whole space exactly. All perfect codes over prime-power alphabets were classified in the 1970s. For alphabets such as six symbols it is still unknown whether any non-trivial perfect code exists.
status: attempted
category: coding-theory
posed_by: folklore after van Lint and Tietäväinen
posed_year: 1973
tags: [coding-theory, perfect-codes, hamming-scheme, sphere-packing, combinatorics]
lean_status: pending
---

## Statement

Let $q \ge 2$ and $n \ge 1$ be integers and $Q = \{0, 1, \dots, q-1\}$. A code $C \subseteq Q^n$ is
**$e$-perfect** ($e \ge 1$) if the Hamming balls of radius $e$ centred at the codewords partition
$Q^n$; then
$$|C| \sum_{i=0}^{e} \binom{n}{i} (q-1)^i = q^n.$$
Call $C$ **non-trivial** if $e \ge 1$ and $|C| \ge 2$ and $C$ is not a binary repetition code of odd
length. (This excludes the whole space, single codewords whose ball is everything, and the binary
repetition codes.)

**Problem.** Prove or disprove: there exist an integer $q \ge 2$ that is *not* a prime power, an
$n \ge 1$, an $e \ge 1$, and a non-trivial $e$-perfect code $C \subseteq Q^n$.

The smallest open test case for $q=6$ is $e = 1$, $n = 43$: does a $1$-perfect code of length $43$
over a $6$-letter alphabet exist? It would have $6^{43}/216$ codewords. (Revised 2026-12-12: the
previously listed length $19$ is excluded by Heden and Roos (2011), since $1+5\cdot19=96\nmid6^{19-16+1}$.
The case $q=10$, $n=11$ also passes every known test, and no published exclusion was found.)

## Background

Perfect codes are the extremal objects of the sphere-packing bound. Over prime-power alphabets their
parameters were completely classified around 1973: every non-trivial perfect code has the parameters
of a Hamming code or of the binary or ternary Golay code. The classification uses Lloyd's theorem,
which applies to arbitrary, nonlinear codes through the Hamming association scheme. Over alphabets
whose size is not a prime power there is no field structure, codes need not be linear or even
additive, and the classification is incomplete. The problem has been open for over fifty years.

## What is known

- **Prime-power alphabets.** For $q = p^r$, every non-trivial perfect code has the parameters of a
  Hamming code ($e = 1$) or of the binary Golay code ($e = 3$, $n = 23$, $q = 2$) or the ternary Golay
  code ($e = 2$, $n = 11$, $q = 3$) (van Lint 1971; Tietäväinen 1973; independently Zinoviev–Leontiev
  1973).
- **$e \ge 3$.** No non-trivial perfect codes exist for $e \ge 3$ over any non-prime-power $q$
  (Best 1982; Hong 1984).
- **$e = 2$.** Ruled out for many non-prime-power $q$ (Bassalygo–Zinoviev–Leontiev–Feldman 1975;
  Reuvers 1977). The cases left open are $e = 1$ and $e = 2$ for composite $q$ with at least two
  distinct prime factors.
- **$q = 6$, $e = 1$.** The sphere-packing condition $1 + 5n \mid 6^n$ forces $1 + 5n = 2^a 3^b$,
  giving admissible lengths $n = 7, 19, 43, 97, 115, 259, \dots$ (Lloyd's condition also requires $1+5n\equiv1\pmod5$ and an integer Lloyd root). No $1$-perfect code of length $7$ over $q = 6$
  exists; this is equivalent to the non-existence of a pair of orthogonal Latin squares of order $6$
  (Golomb–Posner 1964). Heden–Roos and Phelps–Villanueva established strong algebraic and length
  restrictions (see the survey Heden 2008). In particular the Heden–Roos condition
  $V\mid q^{\,n-x+1}$ ($V=1+5n$, $x$ the Lloyd root) excludes $n=19$ ($x=16$, $96\nmid6^4$); $n=43$
  ($V=216$, $x=36$) passes it and is open (corrected 2026-12-12).
- **Radius two, two prime divisors (2026-12-12, codex-new-r1-h, unrefereed).** Nontrivial $2$-perfect codes are excluded whenever $q$ has exactly two distinct prime divisors, with arbitrary exponents, because the gap between the Lloyd roots has prime support in $q$. [Attempt](../attempts/perfect-codes-non-prime-power/2026-12-12-codex-new-r1-h.md).
- **Integrality arguments cannot go beyond Heden–Roos (2026-12-12, unrefereed).** An integer-valued (signed) function with every radius-one ball summing to 1 exists on $H(n,q)$ iff sphere packing, Lloyd's condition and a local condition at each prime power $p^e\,\|\,q$ hold, and the local condition implies Heden–Roos. On all 326 admissible parameter sets with $q\le200$ not a prime power and $n\le20000$, the relaxation is feasible exactly when Heden–Roos holds (5 infeasible, including $(6,19)$; 321 feasible, including $H(7,6)$, $H(43,6)$, $H(11,10)$). So lattice, congruence, projection and weight-distribution arguments cannot exclude these cases; any proof must use that codes are 0/1. [Attempt](../attempts/perfect-codes-non-prime-power/2026-12-12-claude-opus-5-5-integral-relaxation.md).
- **Pitfall.** Over non-prime-power $q$ codes need not be linear, so only tools valid for
  arbitrary codes (such as Lloyd's theorem) apply. For $q = 6$, $n = 43$ the sphere-packing,
  Lloyd and Heden–Roos conditions all hold (Lloyd root $x = 36$), which makes algebraic elimination hard.

## References

- A. Tietäväinen, "On the nonexistence of perfect codes over finite fields," SIAM J. Appl. Math.,
  1973.
- M. R. Best, "Perfect codes hardly exist," IEEE Trans. Inf. Theory, 1982.
- Y. Hong, "On the nonexistence of unknown perfect 6- and 8-codes in Hamming schemes $H(n, q)$ with
  $q$ arbitrary," Osaka J. Math., 1984.
- O. Heden, "A survey of perfect codes," Adv. Math. Commun., 2008.
