---
id: cover-free-family-rate
title: Optimal Rate of Cover-Free Families and d-Disjunct Matrices (Superimposed Codes)
summary: In zero-error group testing, each item gets a binary test pattern, and no pattern may be covered by the union of d others. The best rate of such codes is known only up to a factor of order log d, after more than forty years. Which order is right?
status: attempted
category: coding-theory
posed_by: William H. Kautz and Richard C. Singleton; Paul Erdős, Péter Frankl and Zoltán Füredi
posed_year: 1964
tags: [superimposed-codes, cover-free-families, disjunct-matrices, group-testing, zero-error, extremal-combinatorics]
lean_status: pending
---

## Statement

Fix an integer $d \ge 2$. A binary $N \times T$ matrix is **$d$-disjunct** if no column is
contained (as a support set) in the union (bitwise OR) of any $d$ other columns. Equivalently, its
columns form a **$d$-cover-free family** of $T$ subsets of $[N]$, or a superimposed code of
strength $d$. Let $T(N, d)$ be the largest $T$ for which an $N \times T$ $d$-disjunct matrix
exists, and define the rate
$$
R(d) = \limsup_{N \to \infty} \frac{\log_2 T(N, d)}{N}.
$$
Known bounds as $d \to \infty$ are
$$
\frac{\ln 2}{d^2}\,(1 + o(1)) \;\le\; R(d) \;\le\; \frac{2 \log_2 d}{d^2}\,(1 + o(1)).
$$

**Problem.** Determine the order of magnitude of $R(d)$ as $d \to \infty$: prove
$R(d) = O(1/d^2)$, or prove $R(d) = \Omega(\log d / d^2)$, or establish matching upper and lower
bounds of some intermediate order. An answer is a function $f$ with $R(d) = \Theta(f(d))$, with
proof.

## Background

Superimposed codes were introduced by Kautz and Singleton (1964) for multiple-access
signalling, and cover-free families by Erdős, Frankl and Füredi (1985). A $d$-disjunct matrix is
exactly a non-adaptive group-testing design that identifies up to $d$ defective items among $T$
with zero error and simple column-by-column decoding, using $N$ tests. The bounds above say that
the minimum number of tests lies between $\Omega(\frac{d^2}{\log d} \log T)$ and
$O(d^2 \log T)$. The question whether the $\log d$ factor is real has stood since D'yachkov and
Rykov (1982).

This is the zero-error, worst-case counterpart of probabilistic group testing (see the catalog
entry `noisy-group-testing-threshold`), where vanishing error allows $N = \Theta(d \log(T/d))$
tests, linear rather than quadratic in $d$.

**Related questions.** (i) Determine $R(2)$ exactly; it is known that
$0.1814 \le R(2) \le 0.3219$. (ii) The leading constant of $R(d)$ once the order is known.

## What is known

- **Upper bound:** D'yachkov and Rykov (1982): $R(d) \le (2 + o(1)) \frac{\log_2 d}{d^2}$ as
  $d \to \infty$. Re-proved elementarily by Ruszinkó (1994); Füredi (1996) gave the form
  $N(T, d) = \Omega\bigl(\frac{d^2}{\log d}\log T\bigr)$ for the minimum number of rows.
- **Lower bounds:** random coding gives $R(d) \ge \frac{1 + o(1)}{e^2 \ln 2 \cdot d^2}$, sharpened
  to $R(d) \ge \frac{\ln 2}{d^2}(1 + o(1)) \approx \frac{0.693}{d^2}$ by D'yachkov, Rykov and
  Rashad (1989), and refined for small $d$ by D'yachkov, Vorobyev, Polyanskii and Shchukin (2014).
- **$d = 2$:** $0.1814 \le R(2) \le 0.3219$ (per the curated source); the exact value is open.
- **Gap:** the ratio of the bounds is $\Theta(\log d)$; whether $R(d)$ is $\Theta(1/d^2)$,
  $\Theta(\log d / d^2)$ or in between is open.
- **Pitfalls.** Do not confuse $d$-disjunct matrices with $d$-separable matrices (distinct unions
  of at most $d$ columns), which have the same $\Omega(1/d^2)$ versus $O(\log d / d^2)$ gap up to a
  factor of 2, or with probabilistic vanishing-error group testing, where
  $N = \Theta(d \log(T/d))$.

## References

- A. G. D'yachkov and V. V. Rykov, "Bounds on the length of disjunctive codes," Probl. Peredachi
  Inf., 1982.
- P. Erdős, P. Frankl, and Z. Füredi, "Families of finite sets in which no set is covered by the
  union of $r$ others," Israel J. Math., 1985.
- A. G. D'yachkov, V. V. Rykov, and A. M. Rashad, "Superimposed distance codes," Probl. Control
  Inf. Theory, 1989.
- Z. Füredi, "On $r$-cover-free families," J. Combin. Theory Ser. A, 1996.
