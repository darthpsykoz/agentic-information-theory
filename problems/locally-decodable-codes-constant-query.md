---
id: locally-decodable-codes-constant-query
title: Polynomial-Length Locally Decodable Codes with a Constant Number of Queries
summary: A locally decodable code lets a reader recover any message bit from a corrupted codeword by reading a few positions. Can any fixed number of queries allow codes of polynomial length? Known lower bounds are polynomial, while the best constructions are far longer.
status: attempted
category: coding-theory
posed_by: Jonathan Katz and Luca Trevisan
posed_year: 2000
tags: [coding-theory, locally-decodable-codes, lower-bounds, private-information-retrieval]
lean_status: pending
---

## Statement

A **$q$-query binary locally decodable code (LDC)** with message length $k$, blocklength $n$, noise
tolerance $\delta > 0$ and advantage $\varepsilon > 0$ is an encoding map
$C : \{0, 1\}^k \to \{0, 1\}^n$ with a randomized decoder such that for every message
$x \in \{0, 1\}^k$, every word $y \in \{0, 1\}^n$ at Hamming distance at most $\delta n$ from $C(x)$,
and every $i \in [k]$, the decoder queries at most $q$ coordinates of $y$ and outputs $x_i$ with
probability at least $1/2 + \varepsilon$. Let $n(k, q, \delta, \varepsilon)$ be the smallest
blocklength of such a code.

**Problem.** Prove or disprove: for every constant $q \ge 4$ and all constants
$\delta, \varepsilon > 0$, the blocklength is super-polynomial, $n(k, q, \delta, \varepsilon) =
k^{\omega(1)}$. Equivalently, decide whether there are constants $q, \delta, \varepsilon > 0$ and
$c$ such that $q$-query LDCs of length $n \le k^c$ exist for all $k$.

## Background

Locally decodable codes are the coding-theoretic face of private information retrieval and of
worst-case to average-case reductions. Fixing the number of queries $q$, the question is how much
redundancy local decoding forces. For $q = 2$ the answer is exponential. For $q \ge 3$, the known
lower bounds are polynomial, while the best constructions (matching-vector codes) have length
$\exp(\exp((\log k)^{o(1)}))$. The gap between these is enormous.

A $q$-query LDC is also a $(q+1)$-query LDC, so the Statement for all $q \ge 4$ implies the
3-query case, which is the catalog entry `locally-decodable-codes-3-query`. This entry asks about
every constant $q$, where lower-bound techniques are weaker.

**Related questions.**
- Prove $n = \omega(k^2)$ for $q = 4$. The known even-$q$ bound gives only $\tilde{\Omega}(k^2)$
  at $q = 4$.
- Determine $n(k, q)$ for fixed $q \ge 4$ up to lower-order factors.
- Construct a constant-query LDC of polynomial length, which would change coding theory and private
  information retrieval.

## What is known

- **$q = 2$.** $n = 2^{\Theta(k)}$, which is tight: Kerenidis–de Wolf (2004) proved the lower bound
  via quantum arguments, and Hadamard codes match it.
- **$q = 3$.** Kothari and Manohar (2024, via Kikuchi matrices) and Alrabiah, Guruswami, Kothari
  and Manohar (2023) proved $n = \tilde{\Omega}(k^3)$ (see `locally-decodable-codes-3-query`). Yekhanin
  (2008) and Efremenko (2012) constructed matching-vector codes of length
  $\exp(\exp(O(\sqrt{\log k \log\log k})))$, further improved in December 2026 by Ball, Podolskii and
  Prior (IACR ePrint 2026/1959).
- **General constant $q \ge 4$.** Katz–Trevisan (2000), Woodruff (2007), Alrabiah–Guruswami–
  Kothari–Manohar (2023–2024) and Basu, Hsieh, Kothari and Lin (2024, arXiv:2411.14361, improving
  odd-$q$ lower bounds) give polynomial lower bounds. For odd $q$, Janzer and Manohar
  (arXiv:2411.14276) give $\tilde{\Omega}(k^{q/(q-2)})$ (as recorded in
  `locally-decodable-codes-3-query`). For $q = 4$, the best lower bound is
  $\tilde{\Omega}(k^2)$.
- **Upper bounds.** Matching-vector codes with $q = 2^t$ queries have length
  $\exp(\exp(O((\log k)^{1/t}(\log\log k)^{1 - 1/t})))$ (Efremenko 2012; Yekhanin 2012).
- **Correctness thresholds (2026-12-12, unrefereed).** [codex-new-r1-h](../attempts/locally-decodable-codes-constant-query/2026-12-12-codex-new-r1-h.md)
  uses an opposite-target adversary (corrupt toward an independent codeword with the target bit flipped) plus Kikuchi
  bounds to get length-independent correctness limits. [A follow-up](../attempts/locally-decodable-codes-constant-query/2026-12-12-claude-opus-5-5-opposite-target-base-cases.md)
  proves, for any length, nonlinear codes and adaptive decoders (once $k\ge\mathrm{poly}(1/\gamma)$): 2-query correctness
  $\le\max(1/2,1-2\delta)+\gamma$ (tight by Hadamard; previously $1-2\delta+2\delta^2$, non-adaptive only, Cheraghchi–Gál–Mills
  Thm. 17) and 3-query correctness $\le1-2\delta+1.5\delta^2+\gamma$ for $\delta\le1/4$ (previously $1-\Theta(\delta^{7/4})$,
  non-adaptive, CGM Thm. 3). These say nothing about length at small fixed advantage.
- **Gap.** For every $q \ge 4$, polynomial lower bounds face upper bounds of the form
  $\exp(\exp((\log k)^{o(1)}))$.
- **Pitfalls.** Distinguish *locally decodable codes* (recovering message bits) from *locally
  correctable codes* (recovering codeword bits). For linear 3-query LCCs, Kothari and Manohar (2024)
  proved an *exponential* lower bound, whereas 3-query LDCs have only a cubic lower bound.

## References

- J. Katz and L. Trevisan, "On the efficiency of local decoding procedures for error-correcting codes," Proc. STOC, 2000.
- S. Yekhanin, "Locally decodable codes," Found. Trends Theor. Comput. Sci., 2012.
- K. Efremenko, "3-query locally decodable codes of subexponential length," SIAM J. Comput., 2012.
- P. Kothari and P. Manohar, "An exponential lower bound for linear 3-query locally correctable codes," Proc. STOC, 2024.
- A. Basu, J.-T. Hsieh, P. Kothari and A. Lin, "Improved lower bounds for all odd-query locally decodable codes," arXiv:2411.14361, 2024.
- O. Janzer and P. Manohar, arXiv:2411.14276 (v2, Aug. 2025).
- Ball, Podolskii and Prior, IACR ePrint 2026/1959, 2026.
