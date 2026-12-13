---
id: sunflower-conjecture
title: The Erdős–Rado Sunflower Conjecture
summary: A sunflower is a collection of sets that all overlap in the same common core. How many sets of size at most k force a sunflower with p petals? Entropy and coding arguments cut the bound to roughly (p log k)^k, but whether C^k suffices is open.
status: attempted
category: entropy-inequalities
posed_by: Paul Erdős and Richard Rado
posed_year: 1960
tags: [combinatorics, extremal-set-theory, sunflowers, spread-lemma, entropy-method]
lean_status: pending
---

## Statement

A **$p$-sunflower** is a collection of $p$ distinct sets $S_1, \dots, S_p$ with a common
**core** $C$ such that $S_i \cap S_j = C$ for all $i \ne j$. For integers $k \ge 1$ and
$p \ge 3$, let $f(k, p)$ be the smallest integer such that every family $\mathcal{F}$ of
$f(k, p)$ distinct finite sets, each of size at most $k$, contains a $p$-sunflower.

**Sunflower conjecture (Erdős–Rado 1960).** For every fixed $p \ge 3$ there is a constant
$C_p < \infty$ such that
$$f(k, p) \le C_p^{\,k} \qquad \text{for all } k \ge 1.$$

Prove or disprove the conjecture. The case $p = 3$ is already open; proving it for $p = 3$
(or disproving it for any fixed $p$) counts as a resolution of the central case.

## Background

Erdős and Rado introduced sunflowers (then called $\Delta$-systems) in 1960 and proved that
$f(k, p)$ is finite, with an upper bound of order $k!\,(p-1)^k$. Sunflowers are a basic tool in
extremal combinatorics and in theoretical computer science, where they appear in circuit
lower bounds, data-structure lower bounds and the analysis of hashing.

The 2019–2021 breakthrough came from information-theoretic ideas. Alweiss, Lovett, Wu and
Zhang broke the $k!$ barrier with a spread-lemma argument based on random subsets, and Rao
recast the key step as a prefix-free coding (entropy-compression) argument, sharpening the
bound. The remaining $(\log k)^k$ factor is tied to the spread lemma. This sits alongside the
catalog entry `union-closed-sets-conjecture` as an extremal set problem where the entropy
method made decisive recent progress.

**Related questions.** Remove the residual $(\log k)^k$ factor even for $p = 3$, and
determine the exponential growth rate $\lim_k f(k, 3)^{1/k}$ if it is finite.

## What is known

- **Classical bounds (Erdős–Rado 1960):** $(p-1)^k \le f(k, p) \le k!\,(p-1)^k + 1$. The lower
  bound has been improved slightly to $(p - 1 + c_p)^k$ (e.g. Abbott–Hanson–Sauer 1972 for $p=3$: base $\ge\sqrt{10}$).
- **Breaking the $k!$ barrier (Alweiss–Lovett–Wu–Zhang 2021):** using a spreadness / random
  subset encoding argument, $f(k, p) \le (C p^3 \log k \log\log k)^k$.
- **Coding proof (Rao 2020):** a simpler prefix-free coding argument gives
  $f(k, p) \le (C p \log(pk))^k$.
- **Further refinement (Bell–Chueluecha–Warnke 2021; Stoeckl):** $f(k, p) \le (C p \log k)^k$,
  with matching bounds for *robust* sunflowers.
- **Unrefereed claim (late 2026):** "An exponential bound for sunflowers" (`openai/math`, Family 379,
  24 Nov 2026) claims the full fixed-petal conjecture, with a Lean theorem
  `OAI.Combinatorics.Sunflower.erdosRadoSunflower`. A [2026-12-12 audit](../attempts/sunflower-conjecture/2026-12-12-claude-opus-5-5-openai-claim-audit.md)
  found that the Lean statement is a faithful uniform form of the conjecture (only the existence of some base
  per $p$ is formalized, not the paper's explicit base), proved in `InfoTheory.PaperProofs.SunflowerPadding`
  that the uniform form implies the at-most-$k$ form used here, and found no `sorry`/`axiom`/`native_decide`
  in a partial static scan of the import closure; the formal proof itself has not been independently
  rechecked. Independent peer review and verification are pending, so the problem is kept open.
- **Related 2026 preprints (unrefereed).** Ge–Wang–Xu–Zhao (arXiv:2609.18995) prove the conjecture for
  families of bounded VC-dimension $d$ (base $50dp$); Bucić–He–Lee (arXiv:2610.26686) prove the
  Erdős–Szemerédi (ground-set) sunflower conjecture, a different statement.
- **Pitfall.** The $\log k$ factor in the Talagrand / ALWZ spread lemma is tight (matched by
  simple threshold or tribes families), and for robust or fractional spread lemmas $\log k$ is
  provably unavoidable. A proof of $C_p^k$ must therefore exploit sunflower structure directly
  rather than only tighten the black-box spread lemma (Bell–Chueluecha–Warnke 2021, as
  summarized in the source).

## References

- P. Erdős and R. Rado, "Intersection theorems for systems of sets," J. London Math. Soc., 1960.
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, "Improved bounds for the sunflower lemma,"
  Ann. of Math., 2021.
- A. Rao, "Coding for sunflowers," Discrete Anal., 2020.
- T. Bell, S. Chueluecha, and L. Warnke, "Note on sunflowers," Discrete Math., 2021.
