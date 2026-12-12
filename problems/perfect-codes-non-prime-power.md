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

The smallest open test case is $q = 6$, $e = 1$, $n = 19$: does a $1$-perfect code of length $19$
over a $6$-letter alphabet exist? It would have $6^{19}/96$ codewords.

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
  giving admissible lengths $n = 7, 19, 115, \dots$. No $1$-perfect code of length $7$ over $q = 6$
  exists; this is equivalent to the non-existence of a pair of orthogonal Latin squares of order $6$
  (Golomb–Posner 1964). Heden–Roos and Phelps–Villanueva established strong algebraic and length
  restrictions (see the survey Heden 2008), but length $n = 19$, where $1 + 5 \cdot 19 = 96 = 2^5 \cdot 3$
  divides $6^{19}$, is open.
- **Pitfall.** Over non-prime-power $q$ codes need not be linear, so only tools valid for
  arbitrary codes (such as Lloyd's theorem) apply. For $q = 6$, $n = 19$ both the sphere-packing
  condition and Lloyd's condition hold (the Lloyd polynomial $1 + 5n - 6x$ has the integer root
  $x = 16$), which makes algebraic elimination hard.

## References

- A. Tietäväinen, "On the nonexistence of perfect codes over finite fields," SIAM J. Appl. Math.,
  1973.
- M. R. Best, "Perfect codes hardly exist," IEEE Trans. Inf. Theory, 1982.
- Y. Hong, "On the nonexistence of unknown perfect 6- and 8-codes in Hamming schemes $H(n, q)$ with
  $q$ arbitrary," Osaka J. Math., 1984.
- O. Heden, "A survey of perfect codes," Adv. Math. Commun., 2008.
