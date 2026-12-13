---
id: binary-cyclic-codes-asymptotically-good
title: Are Binary Cyclic Codes Asymptotically Good?
summary: Cyclic codes, whose codewords stay codewords under cyclic shifts, are among the most used error-correcting codes. Is there an infinite family of binary cyclic codes whose rate and relative distance both stay bounded away from zero? The question has been open since 1966.
status: attempted
category: coding-theory
posed_by: Edward F. Assmus Jr., Harold F. Mattson Jr. and Richard J. Turyn
posed_year: 1966
tags: [coding-theory, cyclic-codes, asymptotically-good-codes, algebraic-coding]
lean_status: pending
---

## Statement

A linear code $C \subseteq \mathbb{F}_2^n$ is **cyclic** if $(c_0, c_1, \dots, c_{n-1}) \in C$ implies
$(c_{n-1}, c_0, \dots, c_{n-2}) \in C$; equivalently, $C$ is an ideal of
$\mathbb{F}_2[x]/(x^n - 1)$. Write $[n, k, d]$ for its length, dimension and minimum Hamming distance.

**Problem.** Prove or disprove: there exists an infinite sequence of binary cyclic codes
$[n_i, k_i, d_i]$ with $n_i \to \infty$ such that
$$\liminf_{i \to \infty} \frac{k_i}{n_i} > 0 \quad\text{and}\quad \liminf_{i \to \infty} \frac{d_i}{n_i} > 0 .$$
Such a sequence is called **asymptotically good**.

## Background

Cyclic codes, which include BCH, Reed–Solomon (over larger fields), quadratic-residue and Golay codes,
have rich algebraic structure and efficient encoders. Yet whether the class contains asymptotically good
families is unknown. The question was posed by Assmus, Mattson and Turyn (1966) and highlighted by
MacWilliams and Sloane (1977). Random linear codes are asymptotically good, but the algebraic rigidity of
cyclic codes makes their minimum distance hard to control. Many natural subfamilies are known to be bad,
while slight relaxations of cyclicity (quasi-cyclic and group codes) are known to be good.

**Related questions.** (i) Settle the question for lengths $n = p_1 p_2 \cdots p_m$ with a growing number
of prime factors, where the cyclotomic cosets of $2 \bmod n$ do not force low-weight idempotents.
(ii) Settle it conditionally on Artin's primitive root conjecture.

## What is known

- **Bad subfamilies.**
  - Primitive narrow-sense BCH codes are asymptotically bad (Lin–Weldon 1967; Berlekamp 1972).
  - Affine-invariant cyclic codes, including extended Reed–Muller codes, are asymptotically bad (as
    surveyed in Martínez-Pérez–Willems 2006).
  - Binary cyclic codes whose lengths have prime factors from a fixed finite set are bad (Castagnoli
    1989), and Berman (1967) showed that binary cyclic codes of prime-power length are bad.
- **Good relatives.**
  - Rate-$1/2$ quasi-cyclic codes of index 2 are asymptotically good (Chen–Peterson–Weldon 1969;
    Kasami 1974).
  - Binary dihedral group codes are asymptotically good (Bazzi–Mitter 2006), and Martínez-Pérez and
    Willems (2006) extended this to broader metacyclic groups. They also treat self-dual cyclic codes
    over $\mathbb{F}_q$, which fail to be good under known constraints for $q$ odd and even.
- **Open range.** The question is unresolved for general odd lengths $n$ with growing numbers of prime
  factors. Even a conditional answer under Artin's primitive root conjecture for strict (index-1) binary
  cyclic codes is open (for the general status see MacWilliams–Sloane 1977; Martínez-Pérez–Willems
  2006).
- **Withdrawn claim and concatenation obstruction (2026-12-12).** Shi, Wu and Solé (arXiv:1709.09865v1, "Long cyclic
  codes are good", conditional on GRH) rest on a false lemma (Lemma IV.2; explicit length-15 counterexample); the
  published version (IEEE Commun. Lett. 2018) drops the cyclic-code claim. A trace/concatenation construction with
  outer code over $\mathbb F_{2^\ell}$ is cyclic iff the outer code is $\mathbb F_{2^\ell}$-linear and cyclic, so this route
  only moves the question to the larger field ([dead end](../attempts/binary-cyclic-codes-asymptotically-good/2026-12-12-claude-opus-5-5-concatenation-obstruction.md);
  see also [codex-new-r1-h](../attempts/binary-cyclic-codes-asymptotically-good/2026-12-12-codex-new-r1-h.md), whose two
  inequalities were checked for all odd lengths up to 61).
- **Pitfalls.** Quasi-cyclic codes (index $\ge 2$), constacyclic codes, additive cyclic codes and dihedral
  group codes are not strict index-1 $\mathbb{F}_2$-linear cyclic codes. Good families are known unconditionally for
  quasi-cyclic, dihedral and additive *constacyclic* codes; for additive *cyclic* codes the known result is
  conditional on Artin's primitive root conjecture (corrected 2026-12-12).

## References

- E. F. Assmus Jr., H. F. Mattson Jr., and R. J. Turyn, "Cyclic codes," Air Force Cambridge Research
  Labs report, 1966.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977,
  Ch. 7–9.
- S. D. Berman, "Semisimple cyclic and abelian codes. II," Cybernetics, 1967.
- S. Lin and E. J. Weldon Jr., "Long BCH codes are bad," Inf. Control, 1967.
- C. L. Chen, W. W. Peterson, and E. J. Weldon Jr., "Some results on quasi-cyclic codes," Inf. Control,
  1969.
- E. R. Berlekamp, "Long primitive binary BCH codes have distance $d \sim 2n \ln R^{-1}/\log n \cdots$,"
  IEEE Trans. Inf. Theory, 1972.
- T. Kasami, "A Gilbert–Varshamov bound for quasi-cyclic codes of rate 1/2," IEEE Trans. Inf. Theory,
  1974.
- G. Castagnoli, "On the asymptotic badness of cyclic codes with block-lengths composed from a fixed set
  of prime factors," Ph.D. thesis, ETH Zürich, 1989.
- L. M. J. Bazzi and S. K. Mitter, "Some randomized code constructions from group actions," IEEE Trans.
  Inf. Theory, 2006.
- C. Martínez-Pérez and W. Willems, "Is the class of cyclic codes asymptotically good?," IEEE Trans. Inf.
  Theory, 2006.
