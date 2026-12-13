---
id: ingleton-score-four-variable
title: Maximal Ingleton Violation and Boundary Structure of the Four-Variable Entropic Cone
summary: Four random variables can break the Ingleton inequality, a rule that all linear (vector-space) constructions obey. How badly, relative to their joint entropy? The best known violation and the best upper bound differ by almost a factor of two. Behind this lies the unknown curved boundary of the four-variable entropy region.
status: attempted
category: entropy-inequalities
posed_by: Dougherty, Freiling and Zeger (Ingleton score); Matúš (boundary structure)
posed_year: 2011
tags: [entropy-inequalities, entropy-region, ingleton, non-shannon, extreme-rays]
lean_status: pending
---

## Statement

For jointly distributed discrete random variables $A, B, C, D$, write
$H(S)$ for the joint entropy of the variables in $S \subseteq \{A,B,C,D\}$, and let
$$\mathrm{Ing}_{AB} = I(A;B \mid C) + I(A;B \mid D) + I(C;D) - I(A;B)$$
be the **Ingleton expression**. Every vector of joint entropies of four variables, listed
as a point of $\mathbb{R}^{15}$, lies in the entropic set $\Gamma_4^*$; its closure
$\bar\Gamma_4^*$ is a closed convex cone (the almost-entropic cone), and
$\mathrm{Ing}_{AB}$ and $H(ABCD)$ extend to it as linear functionals. Define the
**maximal Ingleton score**
$$s^* = \sup\left\{ \frac{-\mathrm{Ing}_{AB}(h)}{h(ABCD)} \;:\; h \in \bar\Gamma_4^*,\ h(ABCD) > 0 \right\},$$
the largest Ingleton violation per unit of joint entropy (the normalization of
Dougherty, Freiling and Zeger). The supremum over $\Gamma_4^*$ is the same, since the
ratio is continuous on the cone away from $h(ABCD) = 0$.

**Problem.** Determine $s^*$. The known bounds are
$$0.0925 \le s^* \le 3/19 \approx 0.15789$$
(the lower bound is approximately $0.092500$).
An answer is the exact value of $s^*$, or an improvement of either bound with proof.

## Background

The Ingleton inequality $\mathrm{Ing}_{AB} \ge 0$ holds for all ranks of subspaces, hence
for all linearly representable entropy vectors, but not for all entropic vectors. The
Ingleton-violating part of $\bar\Gamma_4^*$ is exactly where the four-variable entropy
region differs from the linear-rank region, and it is where all the non-Shannon structure
lives. The maximal Ingleton score measures how far genuinely non-linear dependence can go;
it bears on the gap between linear and non-linear network codes. This entry is a sharp,
quantitative sub-question of the catalog entry `entropy-region` (the full
characterization of $\bar\Gamma_n^*$); see also `entropy-region-decidability` and
`ingleton-odd-order-groups` (group-characterizable violators).

**Related questions.** (i) Classify the extreme rays and the non-polyhedral curved boundary
of $\bar\Gamma_4^*$ and $\bar\Gamma_5^*$ beyond the known group-characterizable,
Ingleton-violating and Matúš boundary curves. (ii) Do the Ingleton-violating extreme rays of
$\bar\Gamma_4^*$ admit an explicit finite-parameter algebraic characterization? (iii) Do
partial-symmetry slices of $\bar\Gamma_4^*$ admit non-Shannon cuts?

## What is known

- **Non-Shannon inequalities:** Zhang and Yeung (1998) found the first non-Shannon
  inequality for $n = 4$.
- **Non-polyhedrality:** Matúš (2007) proved that $\bar\Gamma_n^*$ is not polyhedral for
  every $n \ge 4$, by constructing an infinite sequence of independent linear
  inequalities.
- **Computer-generated inequalities:** Dougherty, Freiling and Zeger (2011) produced
  hundreds of new inequalities for $n = 4, 5$ via copy lemmas.
- **Symmetric slice settled:** the completely symmetric slice is not open. Chen and Yeung
  (2016) proved that the closure of the symmetric entropic region equals the symmetric
  polymatroid cone $\Gamma_{n,\mathrm{sym}}$ for every $n \ge 2$.
- **Ingleton score bounds:** Boston and Nan (2020) proved the lower bound
  $s^* \ge 0.092500$ (approximately); the published upper bound is $3/19 \approx 0.15789$,
  and a 2026 preprint proposes $19/124 \approx 0.15323$ (2026 preprint, unrefereed).
- **Pitfalls.** Do not claim that the completely symmetric slice is open (Chen and Yeung
  2016). Do not conflate $\Gamma_n^*$ (exact entropic points, not even convex) with its
  closure $\bar\Gamma_n^*$ (almost-entropic points, a closed convex cone).

## References

- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information
  inequalities," IEEE Trans. Inf. Theory, 1998.
- F. Matúš, "Infinitely many information inequalities," Proc. IEEE ISIT, 2007.
- R. Dougherty, C. Freiling, and K. Zeger, "Non-Shannon information inequalities in four
  random variables," arXiv, 2011.
- Q. Chen and R. W. Yeung, "Characterization of the symmetric entropic region," IEEE Trans.
  Inf. Theory, 2016.
- N. Boston and T.-T. Nan, "The Ingleton inequality and the four-atom conjecture,"
  Kybernetika, 2020.
