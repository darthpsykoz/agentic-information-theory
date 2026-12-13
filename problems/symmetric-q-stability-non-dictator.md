---
id: symmetric-q-stability-non-dictator
title: Symmetric q-Stability and Non-Interactive Correlation Distillation Beyond the Dictator Regime (q > 9)
summary: Several parties see independent noisy copies of the same random bits and each outputs one bit; they want all bits to agree. Dictators are optimal for up to nine parties, and majorities win at ten. Which functions are optimal for many parties, and is majority always best?
status: attempted
category: entropy-inequalities
posed_by: Mossel and O'Donnell
posed_year: 2005
tags: [entropy-inequalities, boolean-functions, noise-stability, correlation-distillation, majority]
lean_status: pending
---

## Statement

Let $X \sim \mathrm{Uniform}(\{-1,1\}^n)$ and, for $\rho \in [-1,1]$, let $T_\rho$ be the
Bonami–Beckner noise operator,
$(T_\rho g)(x) = \mathbb{E}[g(Y) \mid X = x]$, where $Y$ is obtained from $x$ by
independently keeping each coordinate with probability $(1+\rho)/2$ and flipping it
otherwise. A Boolean function $g : \{-1,1\}^n \to \{0,1\}$ is **balanced** if
$\mathbb{E}[g(X)] = 1/2$. For real $q > 0$ define the **symmetric $q$-stability**
$$S_q(g, \rho) = \mathbb{E}\big[(T_\rho g)(X)^q + (1 - (T_\rho g)(X))^q\big].$$
For an integer $q = k \ge 2$, $S_k(g,\rho)$ is the probability that $k$ parties, each
seeing an independent $\rho$-correlated noisy copy of $X$ and applying $g$, all output the
same bit (non-interactive correlation distillation, NICD). Because $X$ is uniform,
$S_q(g,-\rho) = S_q(g,\rho)$, so it suffices to take $\rho \in (0,1)$. For odd $m$ let
$\mathrm{Maj}_m(x) = \mathbf{1}[x_1 + \dots + x_m > 0]$, a balanced function of the first
$m$ coordinates. Let
$$M_q(\rho) = \sup_{n \ge 1}\ \sup_{g \text{ balanced on } \{-1,1\}^n} S_q(g, \rho).$$

**Problem.** For $q > 9$ (beyond the proved dictator window), prove or disprove that
majorities are optimal (the dictator is $\mathrm{Maj}_1$, so it is included): for every $q > 9$ and every $\rho \in (0,1)$,
$$M_q(\rho) = \sup_{m \text{ odd}} S_q(\mathrm{Maj}_m, \rho).$$
A disproof should exhibit $(q, \rho)$ and a balanced $g$ (for example a recursive majority
or a tribes-type function) that beats every majority. A proof should also identify the
optimal width $m(q, \rho)$, or show that the supremum is approached only as $m \to \infty$.

## Background

Mossel and O'Donnell (2005) introduced non-interactive correlation distillation: parties
who receive noisy copies of a common random string want to agree on a common random bit
without communicating. They showed that dictators are optimal for two and three parties
and found that, at $k = 10$ parties, the 3-bit majority strictly beats every dictator. The
symmetric $q$-stability functional interpolates between these integer cases. As $q \to 1$
it recovers the balanced Courtade–Kumar mutual-information bound (see the catalog entries
`courtade-kumar` and `li-medard-conjecture`; the latter concerns the one-sided moment
$\mathbb{E}[(T_\rho g)^q]$ for $q \in (1,2]$).

A December 2026 preprint closes the dictator window: dictators are optimal exactly for
$q \in [1/2, 1) \cup (1, 9]$. Outside that window, which functions are optimal is unknown.
This entry asks for the extremizers in the large-$q$ (many-party) regime.

**Related questions.** (i) For $0 < q < 1/2$, determine the *minimizing* balanced
functions of $S_q(g,\rho)$; odd majorities beat dictators there. (ii) Determine the
limiting many-party agreement behaviour of $\sup_g S_k(g, \rho)$ as $k \to \infty$ for
fixed $\rho$. (iii) Settle the unbalanced version ($\mathbb{E}[g] = a \ne 1/2$) of
Tsallis/Rényi $q$-stability for general $(a, \rho)$.

## What is known

- **NICD and the $k = 10$ transition:** Mossel and O'Donnell (2005, arXiv:math/0406504)
  proved that dictators maximize $S_k(g,\rho)$ for $k = 2, 3$ (and for small $\rho$ via
  Fourier level-1 bounds), and showed that the 3-bit majority strictly beats dictators at
  $k = 10$. See also Yang (2007).
- **$k = 4, 5$:** Yu (2023) extended dictator optimality to $k \in \{4, 5\}$.
- **The dictator window (preprint):** Javanmard, Mirrokni and Woodruff (2026,
  arXiv:2612.11578, formally verified in Lean 4) proved dictator optimality for all
  $q \in [1/2, 1) \cup (1, 9]$ and all $\rho \in [-1,1]$, by proving it at the two sharp
  critical endpoints $q = 1/2$ and $q = 9$. This recovers balanced Courtade–Kumar as
  $q \to 1$. They note that odd majorities beat dictators for every $0 < q < 1/2$.
- **Open:** the whole non-dictator regime, $q \ge 10$ (starting at $k = 10$) and
  $0 < q < 1/2$ (Javanmard, Mirrokni and Woodruff 2026).
- **Pitfalls.** Do not assert that dictators are optimal at $q = 10$ or for $q < 1/2$;
  the 3-bit majority beats them in both cases. Do not confuse balanced symmetric
  $q$-stability with unbalanced noise stability $\mathbb{E}[(T_\rho g)^q]$, where Borell's
  theorem gives Gaussian half-spaces in the low-influence limit rather than finite juntas.

## References

- E. Mossel and R. O'Donnell, "Coin flipping from a cosmic source: On error correction of
  truly random bits," Random Struct. Algorithms, 2005 (arXiv:math/0406504).
- K. Yang, "On the non-interactive correlation distillation problem," IEEE Trans. Inf.
  Theory, 2007.
- L. Yu, "On the $q$-stability of Boolean functions," IEEE Trans. Inf. Theory, 2023.
- A. Javanmard, V. Mirrokni, and D. P. Woodruff, "A proof of the symmetric $q$-stability
  conjecture for Boolean functions on $[1/2, 9]$," arXiv:2612.11578, 2026.
