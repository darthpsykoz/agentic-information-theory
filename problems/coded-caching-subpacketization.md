---
id: coded-caching-subpacketization
title: Polynomial Subpacketization for Constant-Rate Coded Caching
summary: Coded caching cuts the broadcast load to a constant independent of the number of users, but the classic scheme splits each file into exponentially many pieces. Can a constant load be reached with a number of pieces that grows only polynomially in the number of users?
status: attempted
category: network-coding
posed_by: Qifa Yan, Minquan Cheng, Xiaohu Tang and Qingchun Chen; Chong Shangguan, Yiwei Zhang and Gennian Ge
posed_year: 2017
tags: [network-coding, coded-caching, subpacketization, placement-delivery-array, ruzsa-szemeredi]
lean_status: pending
---

## Statement

A **placement delivery array** (PDA) with parameters $(K, F, Z, S)$ is an $F \times K$ array $P$ whose entries are either the symbol $*$ or
integers in $\{1, \dots, S\}$, each integer occurring at least once, such that

1. every column contains exactly $Z$ stars, and
2. for any two distinct cells $(j_1, k_1) \ne (j_2, k_2)$ with $P_{j_1 k_1} = P_{j_2 k_2} = s \in \{1, \dots, S\}$: $j_1 \ne j_2$, $k_1 \ne k_2$, and
   $P_{j_1 k_2} = P_{j_2 k_1} = *$.

A $(K, F, Z, S)$ PDA yields a centralized coded caching scheme for $K$ users and $N \ge K$ files with uncoded placement,
subpacketization $F$ (each file split into $F$ packets), cache ratio $\gamma = M/N = Z/F$ and worst-case delivery rate $R = S/F$
(Yan, Cheng, Tang and Chen 2017). For $\gamma \in (0, 1)$ and $c > 0$ let $F^*_{\gamma, c}(K)$ be the least $F$ for which a $(K, F, Z, S)$
PDA with $Z/F \le \gamma$ and $S/F \le c$ exists ($\infty$ if none). The cache ratio is a resource, so it is bounded above: with
$Z = F$ every entry is a star and the rate is $0$.

**Problem.** Prove or disprove: there exist $\gamma \in (0, 1)$, $c > 0$ and $\alpha > 0$ such that $F^*_{\gamma, c}(K) \le K^\alpha$ for all sufficiently
large $K$. That is, decide whether constant-rate coded caching with constant cache ratio is possible with polynomial
subpacketization. A disproof would ideally show $F^*_{\gamma, c}(K) = \exp(\Omega(K^\beta))$ for some $\beta > 0$.

## Background

In the Maddah-Ali–Niesen model a server holds $N$ files, each of $K$ users has a cache of $M$ files filled before demands are
known, and the server then broadcasts to satisfy all demands. Coded multicasting makes the worst-case load bounded in $K$
for fixed $\gamma$, a gain that grows with the number of users. The catch is subpacketization: the original scheme splits each
file into $\binom{K}{K\gamma}$ packets, exponential in $K$, which already fails for a few dozen users in practice. Placement delivery
arrays capture uncoded placement with one-shot linear delivery and turn the tradeoff between subpacketization and rate into
a combinatorial problem, linked to Ruzsa–Szemerédi $(6, 3)$-free hypergraphs.

The exact rate–memory tradeoff without any constraint on $F$ is the catalog entry `coded-caching-exact-tradeoff`.

**Related questions.**
- Determine the minimum subpacketization $F_{\min}(K, \gamma, R)$ for a given constant rate $R$, including general (not PDA-based)
  uncoded-placement, linear-delivery schemes.
- Determine $F_{\min}$ when the rate must be $o(K)$ rather than $O(1)$.

## What is known

- **Maddah-Ali–Niesen.** Maddah-Ali and Niesen (2014) achieved $R_{\mathrm{MAN}} = \frac{K(1 - \gamma)}{1 + K\gamma} < 1/\gamma = O(1)$, with exponential subpacketization
  $F = \binom{K}{K\gamma} = 2^{\Theta(K)}$ (source entry).
- **Finite-length analysis.** Shanmugam, Ji, Tulino, Llorca and Dimakis (2016) analysed caching-aided coded multicasting at finite file
  lengths (source entry, reference only).
- **PDAs.** Yan, Cheng, Tang and Chen (2017) unified uncoded-placement schemes through PDAs and reduced the base of the exponential,
  for example $F = q^{K/q}$ (source entry).
- **Lower bound.** Shangguan, Zhang and Ge (2018) linked PDAs to Ruzsa–Szemerédi $(6, 3)$-free hypergraphs and proved that for fixed
  $\gamma$, constant rate is impossible with linear subpacketization: every constant-rate PDA needs $F = \omega(K)$ (source entry).
- **Upper bounds.** Shanmugam, Tung and Wilson (2017) achieved $F = \exp(O(\sqrt K))$ with near-constant rate, and constructions from
  Ruzsa–Szemerédi graphs achieve $F = K^{1 + \delta}$ with rate $R = K^\varepsilon$, not $O(1)$ (source entry).
- **Open.** Between the superlinear lower bound $F = \omega(K)$ and the best constructions for $R = O(1)$, with $F = \exp(\Theta(\sqrt K))$ or
  $2^{cK}$ depending on the target rate, neither $F = \exp(\Omega(K^\alpha))$ nor a polynomial-$F$ constant-rate scheme is known
  (source entry).
- **Pitfalls.** Distinguish exact rate $R = R_{\mathrm{MAN}}$, where exponential $F$ is essentially unavoidable, from constant rate $R = O_\gamma(1)$,
  where Ruzsa–Szemerédi constructions shrink $F$ dramatically at the cost of a worse constant factor in $R$ (source entry).

## References

- M. A. Maddah-Ali and U. Niesen, "Fundamental limits of caching," IEEE Trans. Inf. Theory, 2014.
- K. Shanmugam, M. Ji, A. M. Tulino, J. Llorca, and A. G. Dimakis, "Finite-length analysis of caching-aided coded multicasting," IEEE Trans. Inf. Theory, 2016.
- Q. Yan, M. Cheng, X. Tang, and Q. Chen, "On the placement delivery array design for centralized coded caching scheme," IEEE Trans. Inf. Theory, 2017.
- C. Shangguan, Y. Zhang, and G. Ge, "Centralized coded caching schemes: A hypergraph theoretical approach," IEEE Trans. Inf. Theory, 2018.
