---
id: explicit-gilbert-varshamov-binary
title: Explicit Binary Codes Meeting the Gilbert–Varshamov Bound
summary: Random binary codes reach the Gilbert–Varshamov tradeoff between rate and minimum distance, but nobody knows how to build such codes deterministically in polynomial time for any constant relative distance. Explicit constructions stop short, except at distances very close to one half.
status: attempted
category: coding-theory
posed_by: folklore (since Gilbert 1952 and Varshamov 1957)
posed_year: 1957
tags: [coding-theory, explicit-codes, gilbert-varshamov, binary-codes, derandomization]
lean_status: pending
---

## Statement

Let $H_2(\delta) = -\delta\log_2\delta - (1-\delta)\log_2(1-\delta)$. A family of binary codes
$C_i \subseteq \{0,1\}^{n_i}$ with $n_i \to \infty$ is **explicit** if there is a deterministic
algorithm that, given $i$, outputs a description of $C_i$ (a generator matrix if $C_i$ is linear, or an
encoding circuit otherwise) in time polynomial in $n_i$. The family has rate $R$ and relative
distance $\delta$ if $\liminf_i \frac{1}{n_i}\log_2|C_i| \ge R$ and every two distinct codewords of $C_i$
differ in at least $\delta n_i$ positions.

**Problem.** Construct, for some constant $\delta \in (0, 1/2)$ and every $\varepsilon > 0$, an explicit
family of binary codes with relative distance at least $\delta$ and rate at least
$1 - H_2(\delta) - \varepsilon$ (the running time may depend on $\varepsilon$, but must be polynomial in
$n_i$ for each fixed $\varepsilon$). The strongest form asks for this at every $\delta \in (0, 1/2)$,
together with a polynomial-time decoder that corrects up to $\delta n_i / 2$ errors. A solution is such
a construction with a proof; a negative answer would require showing that no polynomial-time
algorithm can do this.

## Background

Gilbert (1952) and Varshamov (1957) showed that binary codes of rate $1 - H_2(\delta)$ and relative
distance $\delta$ exist, and random linear codes meet this bound with high probability. Turning that
existence proof into a deterministic polynomial-time construction is one of the oldest
derandomization problems in coding theory. Explicit algebraic codes beat the Gilbert–Varshamov (GV)
bound over large alphabets, but every known route to the binary alphabet loses rate.

The question asks for constructions; whether the GV rate is optimal for binary codes is the separate
catalog entry `gilbert-varshamov-binary`, and explicit capacity-achieving list decoding is the catalog
entry `explicit-list-decodable-binary`.

**Related questions.** (i) Beat the Zyablov / Blokh–Zyablov concatenated bound at moderate $\delta$
with an explicit code that has a linear-time decoder. (ii) In the low-rate regime
$\delta = 1/2 - \varepsilon$, remove the $o(1)$ loss in Ta-Shma's exponent and construct explicit codes
of rate $\Omega(\varepsilon^2)$.

## What is known

- **Existence.** Random linear codes meet $R_{\mathrm{GV}}(\delta) = 1 - H_2(\delta)$ with high
  probability (Gilbert 1952; Varshamov 1957).
- **Large alphabets.** Algebraic-geometry codes of Tsfasman, Vlăduţ and Zink (1982) beat the $q$-ary GV
  bound for square $q \ge 49$, but binary concatenation (Zyablov 1971; Justesen 1972;
  Katsman–Tsfasman–Vlăduţ 1984) falls strictly below $1 - H_2(\delta)$ for all $\delta \in (0, 1/2)$.
- **Low-rate regime.** Alon, Bruck, Naor, Naor and Roth (1992) built explicit low-rate binary codes from
  pseudo-random graphs. Ta-Shma (2017), using $s$-wide replacement products on Cayley expanders,
  constructed explicit binary codes of distance close to $1/2 - \varepsilon$ and rate
  $\Omega(\varepsilon^{2+o(1)})$, matching the GV exponent $\Theta(\varepsilon^2)$ up to $o(1)$ in the
  exponent. Jeronimo, Quintana, Srivastava and Tulsiani (FOCS 2020, arXiv:2011.05500) gave
  polynomial-time unique decoding for Ta-Shma-type codes of rate $\Omega(\varepsilon^{2+\beta})$ (as
  recorded in the catalog entry `explicit-list-decodable-binary`).
- **Constant distance.** No deterministic $\mathrm{poly}(n)$-time construction is known to reach
  $1 - H_2(\delta)$ at any constant $\delta \in (0, 1/2)$. The best explicit constructions rely on
  Wozencraft's ensemble or derandomized linear codes, which either need super-polynomial time or fall
  short of $1 - H_2(\delta)$ (Guruswami–Rudra–Sudan 2023).
- **Pitfalls.** Probabilistic or Monte Carlo constructions (random linear codes or Wozencraft ensembles
  using $\Omega(n)$ random bits) and large-alphabet algebraic-geometry codes are not deterministic
  polynomial-time binary constructions. Explicit capacity-achieving codes for random BSC noise (polar
  codes, spatially coupled LDPC codes) do not guarantee minimum distance $\delta n$.

## References

- E. N. Gilbert, "A comparison of signalling alphabets," Bell Syst. Tech. J., 1952.
- R. R. Varshamov, "Estimate of the number of signals in error correcting codes," Dokl. Akad. Nauk
  SSSR, 1957.
- V. V. Zyablov, "An estimate of the complexity of constructing binary linear cascade codes,"
  Probl. Inf. Transm., 1971.
- J. Justesen, "A class of constructive asymptotically good algebraic codes," IEEE Trans. Inf. Theory,
  1972.
- M. A. Tsfasman, S. G. Vlăduţ, and Th. Zink, "Modular curves, Shimura curves, and Goppa codes,
  better than Varshamov–Gilbert bound," Math. Nachr., 1982.
- G. L. Katsman, M. A. Tsfasman, and S. G. Vlăduţ, "Modular curves and codes with a polynomial
  construction," IEEE Trans. Inf. Theory, 1984.
- N. Alon, J. Bruck, J. Naor, M. Naor, and R. M. Roth, "Construction of asymptotically good low-rate
  error-correcting codes through pseudo-random graphs," IEEE Trans. Inf. Theory, 1992.
- A. Ta-Shma, "Explicit, almost optimal, epsilon-balanced codes," Proc. ACM STOC, 2017.
- F. G. Jeronimo, D. Quintana, S. Srivastava, and M. Tulsiani, "Unique decoding of explicit
  $\varepsilon$-balanced codes near the Gilbert–Varshamov bound," Proc. IEEE FOCS, 2020
  (arXiv:2011.05500).
- V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*, 2023.
