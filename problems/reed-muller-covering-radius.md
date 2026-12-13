---
id: reed-muller-covering-radius
title: Covering Radius of Reed–Muller Codes (Maximum Nonlinearity of Boolean Functions)
summary: How far can a Boolean function on m variables be from every affine function? This equals the covering radius of the first-order Reed–Muller code. The answer is known for even m and for odd m up to 9 but open for every odd m from 11 on; for m = 11 it lies between 996 and 1000.
status: attempted
category: coding-theory
posed_by: classical; see Cohen, Honkala, Litsyn and Lobstein (1997)
posed_year: 1972
tags: [coding-theory, reed-muller-codes, covering-radius, boolean-functions, nonlinearity]
lean_status: pending
---

## Statement

For integers $0 \le r \le m$, the binary Reed–Muller code $\operatorname{RM}(r, m)$ of length $n = 2^m$
is the set of evaluation vectors, over all points of $\mathbb{F}_2^m$, of the Boolean polynomials in
$m$ variables of degree at most $r$. Its **covering radius** is
$$\rho(r, m) = \max_{f : \mathbb{F}_2^m \to \mathbb{F}_2} \; \min_{g \in \operatorname{RM}(r, m)} d_H(f, g),$$
where $d_H$ is Hamming distance between truth tables. Equivalently, $\rho(r, m)$ is the largest
$r$-th order nonlinearity of an $m$-variable Boolean function. For $r = 1$, it is the largest
distance from a Boolean function to the set of affine functions.

**Problem.** Determine $\rho(1, m)$ for some odd $m \ge 11$. The first open case is $m = 11$, where
$996 \le \rho(1, 11) \le 1000$.

## Background

Covering radius is the worst-case distortion of a code used as a quantizer: every word lies within
$\rho$ of some codeword. For first-order Reed–Muller codes it is also a central quantity in
cryptography, where high nonlinearity of Boolean functions resists linear cryptanalysis. For even
$m$ the answer has been known since the 1970s, through bent functions. For odd $m$ it is a classical
open problem, and it showed a surprise in 1983, when Patterson and Wiedemann beat the natural
bent-concatenation construction at $m = 15$. The related catalog entry
`reed-muller-capacity-general-dmc` concerns Reed–Muller codes as capacity-achieving codes, a different
question. The entry `normality-binary-linear-codes` concerns normality, a covering-radius property.

**Related questions.**
- *Asymptotics for odd $m$.* Write $\rho(1, m) = 2^{m-1} - c_m 2^{m/2}$. Determine the asymptotic
  value of $c_m$ over odd $m$ (whether $c_m$ converges, and to what). Known bounds place it in
  $[1/2, 1/\sqrt{2}]$.
- *Second order.* Determine $\rho(2, m)$ for $m \ge 7$, and more generally exact or tight asymptotic
  values of $\rho(r, m)$.

## What is known

- **Parseval upper bound.** For all $m$, $\rho(1, m) \le 2^{m-1} - 2^{m/2-1}$ (see Cohen–Honkala–
  Litsyn–Lobstein 1997; Carlet 2021).
- **Even $m$.** Bent functions attain the Parseval bound, so
  $\rho(1, m) = 2^{m-1} - 2^{m/2-1}$ (Rothaus 1976).
- **Small odd $m$.** $\rho(1, 1) = 0$, $\rho(1, 3) = 2$, $\rho(1, 5) = 12$ and $\rho(1, 7) = 56$
  (Berlekamp–Welch 1972 for $m = 5$; Mykkeltveit 1980 for $m = 7$).
- **$m = 9$.** Kavut, Maitra and Yücel (2007) found rotation-symmetric functions giving
  $\rho(1, 9) \ge 242 > 240$. Independent October–November 2026 preprints (arXiv:2610.17871,
  arXiv:2611.00890, IACR ePrint 2026/2529; pending peer review) settle $\rho(1, 9) = 242$.
- **Beating bent concatenation.** The bent-concatenation bound gives
  $\rho(1, m) \ge 2^{m-1} - 2^{(m-1)/2}$ for odd $m$. Patterson and Wiedemann (1983) proved
  $\rho(1, 15) \ge 16276 > 2^{14} - 2^7 = 16256$, which beats this bound for all odd $m \ge 15$.
  It is also beaten at $m = 9, 11, 13$, so it is not tight for odd $m \ge 9$.
- **$m = 11$.** $996 \le \rho(1, 11) \le 1000$, against the quadratic/bent-concatenation baseline
  $992$ (as summarized in the curated source list).
  The lower bound 996 is attained by Kavut's modified Patterson–Wiedemann functions, invariant under the
  order-23 subgroup of $\mathrm{GF}(2^{11})^*$ (the $(89,23)$ class; Kavut, Des. Codes Cryptogr. 2024).
  A 2026-12-12 attempt ([dead end](../attempts/reed-muller-covering-radius/2026-12-12-claude-opus-5-5-subgroup-invariant-classes.md),
  unrefereed) shows that order-89-invariant functions have nonlinearity $\le980$, the order-23-plus-Frobenius
  class tops out at 981 (exhaustive), and in the $(89,23)$ class only 995, 996, 997 exceed 992; deciding 997
  there reduces to a sparse $\pm1$ problem (89 signs summing to $-1$ with all correlations against a fixed
  ternary cyclotomic sequence in $[-7,5]$), which solvers did not settle.
- **Asymptotics.** For odd $m$, $c_m$ lies between $1/2$ (Parseval) and $1/\sqrt{2}$
  (bent concatenation); its asymptotic value is open.
- **Higher order.** $\rho(3, 8) = 56$ was resolved in a 2026 preprint by Zhao and Wu (pending peer
  review).
- **Pitfalls.** Do not assume the bent-concatenation bound $2^{m-1} - 2^{(m-1)/2}$ is tight for odd
  $m \ge 9$. Note that $\rho(1, 9) = 242$ and $\rho(3, 8) = 56$ are resolved (in preprints).

## References

- O. S. Rothaus, "On 'bent' functions," J. Combin. Theory Ser. A, 1976.
- J. Mykkeltveit, "The covering radius of the (128, 8) Reed–Muller code is 56," IEEE Trans. Inf. Theory, 1980.
- N. J. Patterson and D. H. Wiedemann, "The covering radius of the (2^15, 16) Reed–Muller code is at least 16276," IEEE Trans. Inf. Theory, 1983.
- G. Cohen, I. Honkala, S. Litsyn and A. Lobstein, *Covering Codes*, Elsevier, 1997.
- S. Kavut, S. Maitra and M. D. Yücel, "Search for Boolean functions with excellent profiles in the rotation symmetric class," IEEE Trans. Inf. Theory, 2007.
- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge Univ. Press, 2021.
- Preprints on ρ(1, 9) = 242: arXiv:2610.17871; arXiv:2611.00890; IACR ePrint 2026/2529.
