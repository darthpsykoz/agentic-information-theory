---
id: sum-difference-entropy-ratio
title: Sharp Ratio Between Sum and Difference Entropies of IID Variables
summary: Adding two independent copies of a random integer and subtracting them raise its entropy by different amounts, but never by more than a factor of 2 relative to each other. What are the exact extreme ratios? Known constructions stay strictly inside the proved range.
status: attempted
category: entropy-inequalities
posed_by: Mokshay Madiman and Ioannis Kontoyiannis; Amos Lapidoth and Gábor Pete
posed_year: 2008
tags: [entropy-inequalities, additive-combinatorics, sumset-inequalities]
lean_status: pending
---

## Statement

Let $X, Y$ be independent and identically distributed integer-valued random variables with finite
Shannon entropy $H(X)$, and assume $X$ is not almost surely constant. Define the entropy increments
$$\Delta_+ = H(X + Y) - H(X), \qquad \Delta_- = H(X - Y) - H(X),$$
which are both positive under these assumptions. Let
$$c_{\max} = \sup \frac{\Delta_+}{\Delta_-}, \qquad c_{\min} = \inf \frac{\Delta_+}{\Delta_-},$$
over all such distributions of $X$ on $\mathbb{Z}$. It is known that
$\tfrac12 \le c_{\min} \le c_{\max} \le 2$.

**Problem.** Determine $c_{\max}$ and $c_{\min}$ exactly. In particular, decide whether
$c_{\max} = 2$ and whether $c_{\min} = 1/2$.

## Background

Sumset theory in additive combinatorics compares $|A + A|$ and $|A - A|$ for a finite set $A$. Sets
with more sums than differences (MSTD sets) exist, but the two sizes are polynomially related by
Ruzsa's triangle inequality. Tao (2010) developed the entropy analogue, in which
$H(X \pm Y)$ plays the role of $\log|A \pm A|$. Comparing the entropies of sums and differences is
then the entropic version of the sum–difference question. The sharp constants measure how
asymmetric a distribution can be. The catalog entry `entropic-doubling-constant` concerns a
different sharp constant from entropic sumset theory, in the polynomial Freiman–Ruzsa inequality.

**Related questions.**
- The same question for continuous random variables on $\mathbb{R}$ with differential entropy $h$,
  where the bounds $\tfrac12 \le \frac{h(X+Y) - h(X)}{h(X-Y) - h(X)} \le 2$ also hold.
- The same question on finite abelian groups.

## What is known

- **Ratio bounds.** Using Ruzsa's entropic triangle inequality (Tao 2010), Madiman and Kontoyiannis
  (2010) proved $\frac12 \le \frac{h(X+Y) - h(X)}{h(X-Y) - h(X)} \le 2$ for i.i.d. continuous
  variables, and similarly $\frac12 \le \Delta_+/\Delta_- \le 2$ for Shannon entropy on any abelian
  group. Submodularity gives the forms $H(X - Y) \le 2H(X + Y) - H(X)$ and
  $H(X + Y) \le 3H(X - Y) - 2H(X)$.
- **Additive gap is unbounded.** Lapidoth and Pete (2008) showed that the additive gap
  $H(X + Y) - H(X - Y)$ can be arbitrarily large on $\mathbb{Z}$ (mirroring MSTD sets).
- **Small groups.** Abbe, Li and Madiman (2017) proved $H(X - Y) \ge H(X + Y)$ universally on
  $\mathbb{Z}/3\mathbb{Z}$, and showed that violations exist on larger cyclic groups.
- **Gap.** The upper bound $c_{\max} \le 2$ (or $3$, depending on the exact submodularity form) is
  not known to be tight. The best certified constructions give $c_{\max}>1.0536$ and $c_{\min}<0.7117$
  ([codex-scheduled](../attempts/sum-difference-entropy-ratio/2026-12-12-codex-scheduled.md), 2026-12-12, unrefereed);
  see also [codex-new-r1-e](../attempts/sum-difference-entropy-ratio/2026-12-12-codex-new-r1-e.md).
- **Large maximum atom.** For maximum atom $1-q$ and $0<q\le 10^{-3}$, the sharp upper ratio
  is $(1-q(1-1/c_{\max}))^{-1}$. As $q\downarrow0$, the sharp lower ratio is
  $1-(2\log 2+o(1))/\log(1/q)$. See the [2026-12-13 attempt](../attempts/sum-difference-entropy-ratio/2026-12-13-codex-scheduled.md)
  (unrefereed).
- **Discrete = continuous.** Makkuva and Wu (arXiv:1601.07498, Prop. 1) show the integer and continuous constants
  coincide and do not depend on dimension, and call the problem open.
- **Set version settled; transfer fails.** For sets, both exponents are sharp (Lin–Li 2026; Bloom), via
  $A=(G\times\{0\})\cup(B\times S)$. A [2026-12-12 dead-end attempt](../attempts/sum-difference-entropy-ratio/2026-12-12-claude-opus-5-5-linli-transfer-obstruction.md)
  shows the natural entropic analogue is inert: the mixture's ratio is, up to an $O(h(\lambda))$ error, a mediant of $1$
  and the blocks' ratios, so it never beats its building block (about $1.045$ and $0.869$ here).
- **Pitfalls.** Distinguish the *additive* gap $H(X+Y) - H(X-Y)$, which is unbounded in both
  directions on $\mathbb{Z}$, from the *ratio of increments* $\Delta_+/\Delta_- \in [1/2, 2]$. For
  symmetric $X \stackrel{d}{=} -X$, $X + Y \stackrel{d}{=} X - Y$ and the ratio is $1$, so any
  extremal construction must be strongly asymmetric.

## References

- A. Lapidoth and G. Pete, "On the entropy of the sum and of the difference of two independent random variables," Proc. IEEEI, 2008.
- M. Madiman and I. Kontoyiannis, "The entropies of the sum and the difference of two IID random variables are not too different," Proc. IEEE ISIT, 2010.
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," Combin. Probab. Comput., 2010.
- E. Abbe, J. Li and M. Madiman, "Entropies of weighted sums in cyclic groups and an application to polar codes," Entropy, 2017.
