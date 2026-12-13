---
id: extremal-self-dual-72-code
title: Existence of an Extremal Binary Self-Dual [72, 36, 16] Code
summary: Doubly-even self-dual binary codes have a proven ceiling on their minimum distance, and codes reaching it are called extremal. At length 72 such a code would have distance 16. Sloane asked in 1973 whether it exists; decades of symmetry exclusions have neither built one nor ruled it out.
status: attempted
category: coding-theory
posed_by: Neil J. A. Sloane
posed_year: 1973
tags: [coding-theory, self-dual-codes, extremal-codes, automorphism-groups, weight-enumerators]
lean_status: pending
---

## Statement

A binary linear code $C \subseteq \mathbb{F}_2^n$ is **self-dual** if $C = C^\perp$ under the
standard inner product, and **Type II** (doubly even) if, in addition, every codeword has Hamming
weight divisible by $4$. Type II codes exist if and only if $8 \mid n$, and by Mallows and Sloane
(1973) their minimum distance satisfies
$$d(C) \le 4 \lfloor n/24 \rfloor + 4.$$
A Type II code attaining this bound is **extremal**. For $n = 72$ the bound is $d \le 16$.

**Problem (Sloane 1973).** Prove or disprove: there exists a binary Type II self-dual
$[72, 36, 16]$ code.

## Background

Extremal Type II codes are the binary analogues of extremal even unimodular lattices and are
closely tied to designs and modular forms. The extremal codes of lengths $24$ and $48$ are unique:
the extended Golay code and the extended quadratic-residue code. Length $72$ is the first length
at which existence is unknown. Sloane posed the question in 1973, and it has become one of the
best-known open problems on self-dual codes. Most progress has come from excluding possible
automorphisms, which rules out the symmetric constructions one would try first.

## What is known

- **Lengths 24 and 48.** The extremal Type II codes are unique: the extended Golay $[24, 12, 8]$
  code and the extended quadratic-residue $[48, 24, 12]$ code (Houghten–Lam–Thiel–Parker 2003 for
  $n = 48$).
- **Weight enumerator.** The weight enumerator of a hypothetical $[72, 36, 16]$ code is uniquely
  determined, with $A_{16} = 249{,}849$ (Mallows–Sloane 1973).
- **Automorphism group.** A series of algebraic and computational papers (Conway–Pless 1982;
  Borello; Feulner–Nebe 2012; Yankov) restricted the automorphism group of any such code to order
  at most $5$. Baek and Kim (arXiv:2612.10610, December 2026, unrefereed) rule out the remaining
  odd and larger symmetries, giving $|\mathrm{Aut}(C)| \le 2$; that paper notes independent preprints by Tomar and by
  McGuire on the same cases.
- **Fourth-moment method (2026-12-12, unrefereed).** [codex-new-r1-h](../attempts/extremal-self-dual-72-code/2026-12-12-codex-new-r1-h.md)
  bounds a fourth-moment quantity $T_4\in[7{,}629{,}528{,}979{,}440,\ 7{,}861{,}612{,}716{,}144]$. [A follow-up](../attempts/extremal-self-dual-72-code/2026-12-12-claude-opus-5-5-moment-saturation.md)
  confirms it and shows in exact arithmetic that both endpoints are attained by feasible points of the same moment
  program, so only new constraints can shrink it; a random-block model puts $T_4\approx7.6457\times10^{12}$, inside the
  interval, so this method is unlikely to rule out the code.
- **Lattice analogue.** Nebe (2012) constructed an extremal even unimodular lattice
  $\Gamma_{72}$ in dimension $72$.
- **Pitfall.** Nebe's lattice $\Gamma_{72}$ does not yield a binary $[72, 36, 16]$ code via
  Construction A or B. Constructions assuming automorphisms of order at least $3$ are excluded if
  the 2026 preprint is correct.

## References

- N. J. A. Sloane, "Is there a (72, 36) d = 16 self-dual code?," IEEE Trans. Inf. Theory, 1973.
- C. L. Mallows and N. J. A. Sloane, "An upper bound for self-dual codes," Inform. Control, 1973.
- T. Feulner and G. Nebe, "The automorphism group of an extremal $[72,36,16]$ code does not contain
  $Z_7$, $Z_3 \times Z_3$, or $D_{10}$," IEEE Trans. Inf. Theory, 2012.
- G. Nebe, "An even unimodular 72-dimensional lattice of minimum 8," J. Reine Angew. Math., 2012.
- Baek and Kim, "The automorphism group of a self-dual $[72, 36, 16]$ code has order at most 2,"
  arXiv:2612.10610, 2026 (unrefereed).
