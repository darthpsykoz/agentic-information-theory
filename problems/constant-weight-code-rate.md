---
id: constant-weight-code-rate
title: Asymptotic Rate of Binary Constant-Weight Codes
summary: Constant-weight codes are binary codes in which every codeword has the same number of ones. How fast can their size grow with the length at a given relative weight and minimum distance? As for unrestricted binary codes, a large gap separates the best constructions from the best upper bounds.
status: attempted
category: coding-theory
posed_by: Robert McEliece, Eugene Rodemich, Howard Rumsey and Lloyd Welch; Ronald Graham and Neil Sloane
posed_year: 1977
tags: [coding-theory, constant-weight-codes, johnson-scheme, linear-programming-bound, gilbert-varshamov]
lean_status: pending
---

## Statement

For integers $0 \le w \le n$ and $d \ge 1$, let $A(n, d, w)$ be the largest size of a code $C \subseteq \{0,1\}^n$ in which every codeword
has Hamming weight exactly $w$ and any two distinct codewords are at Hamming distance at least $d$. For $\omega \in (0, 1/2]$ and
$0 < \delta < 2\omega(1 - \omega)$, define
$$
R_{\mathrm{cw}}(\delta, \omega) = \limsup_{n \to \infty} \frac1n \log_2 A\big(n, \lfloor \delta n \rfloor, \lfloor \omega n \rfloor\big),
$$
and the Johnson-scheme Gilbert–Varshamov rate
$$
R_{\mathrm{GV}}^{J}(\delta, \omega) = H_2(\omega) - \omega H_2\!\Big(\frac{\delta}{2\omega}\Big) - (1 - \omega) H_2\!\Big(\frac{\delta}{2(1 - \omega)}\Big),
$$
where $H_2$ is the binary entropy function.

**Problem.** Determine $R_{\mathrm{cw}}(\delta, \omega)$ for every $\omega \in (0, 1/2)$ and $0 < \delta < 2\omega(1 - \omega)$. In particular, prove or
disprove that $R_{\mathrm{cw}}(\delta, \omega) = R_{\mathrm{GV}}^{J}(\delta, \omega)$ for all such $(\delta, \omega)$.

## Background

Constant-weight codes are the codes of the Johnson association scheme, just as unrestricted binary codes are the codes of
the Hamming scheme. They arise in optical and power-line communication, in group testing, and as the inner building
block of bounds on unrestricted codes: the second MRRW bound for binary codes is obtained from the Johnson-scheme linear
programming bound through the Bassalygo–Elias reduction (McEliece–Rodemich–Rumsey–Welch 1977). Determining
$R_{\mathrm{cw}}$ is therefore a refinement of the central open problem on the rate of binary codes.

At $\omega = 1/2$ the problem coincides with that for unrestricted binary codes: translating a code of size $A(n, d)$ by a
uniformly random vector puts on average $A(n,d)\binom{n}{n/2}2^{-n}$ codewords at weight $n/2$, so
$R_{\mathrm{cw}}(\delta, 1/2) = \limsup_n \frac1n \log_2 A(n, \lfloor \delta n \rfloor)$ (our observation). That case is the catalog entry
`gilbert-varshamov-binary`, which is why the Statement takes $\omega < 1/2$.

**Related questions.**
- The case $\omega = 1/2$, equivalent to the binary rate function (see `gilbert-varshamov-binary`).
- Do $\limsup$ and $\liminf$ agree in the definition of $R_{\mathrm{cw}}$?

## What is known

- **Lower bound.** Gilbert–Varshamov in the Johnson scheme gives $R_{\mathrm{cw}}(\delta, \omega) \ge R_{\mathrm{GV}}^{J}(\delta, \omega)$
  (Graham–Sloane 1980; source entry).
- **Upper bound.** McEliece, Rodemich, Rumsey and Welch (1977) derived the Delsarte linear-programming bound in the Johnson
  scheme via Hahn polynomials; it also drives the second MRRW bound for unrestricted binary codes via the Bassalygo–Elias
  reduction.
- **Finite length.** Agrell, Vardy and Zeger (2000) and Schrijver (2005) derived tighter finite-length bounds, the latter by
  semidefinite programming in the Terwilliger algebra.
- **2026 improvements.** OpenAI (*Ten Advances*, Ch. 2, August 2026) and Alrabiah and Guruswami (arXiv:2608.09347,
  August 2026) strictly improved asymptotic constant-weight and binary upper bounds over the classical Hahn-polynomial
  bound.
- **Open.** For every admissible $(\delta, \omega)$, a large gap persists between $R_{\mathrm{GV}}^{J}$ and the sharpest
  linear-programming and post-2026 upper bounds, including at $\omega = 1/2$ (source entry).
- **Pitfalls.** Constant-weight codes cannot be linear, since they do not contain $0^n$. The Johnson-space ball volume depends on
  both $\omega$ and $\delta$, so $R_{\mathrm{GV}}^{J}$ is not a function of $\delta$ alone; at $\omega = 1/2$ it equals the binary
  Gilbert–Varshamov rate $1 - H_2(\delta)$.

## References

- R. J. McEliece, E. R. Rodemich, H. Rumsey, and L. R. Welch, "New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities," IEEE Trans. Inf. Theory, 1977.
- R. L. Graham and N. J. A. Sloane, "Lower bounds for constant weight codes," IEEE Trans. Inf. Theory, 1980.
- E. Agrell, A. Vardy, and K. Zeger, "Upper bounds for constant-weight codes," IEEE Trans. Inf. Theory, 2000.
- A. Schrijver, "New code upper bounds from the Terwilliger algebra and semidefinite programming," IEEE Trans. Inf. Theory, 2005.
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Ch. 2, 2026.
- O. Alrabiah and V. Guruswami, arXiv:2608.09347, 2026.
