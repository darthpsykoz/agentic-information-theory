---
id: entropy-estimation-minimax-constant
title: Exact Minimax Constant for Entropy Estimation on Large Alphabets
summary: Entropy of an unknown distribution over a huge alphabet can be estimated from far fewer samples than the alphabet size, and the optimal error rate is known up to constant factors. What is the exact constant? Related gaps remain for Rényi entropy and continuous mutual information.
status: attempted
category: statistical-info-theory
posed_by: Yihong Wu and Pengkun Yang; Jiantao Jiao, Kartik Venkat, Yanjun Han, and Tsachy Weissman
posed_year: 2016
tags: [entropy-estimation, minimax-risk, large-alphabet, polynomial-approximation, property-estimation]
lean_status: pending
---

## Statement

Let $P = (P_1, \dots, P_S)$ be an unknown distribution on an alphabet of size $S$, and observe $n$
i.i.d. samples from $P$. For the Shannon entropy $H(P) = -\sum_i P_i \log P_i$ define the minimax
quadratic risk
$$R^*(n, S) = \inf_{\hat H} \sup_P \mathbb{E}\bigl[(\hat H - H(P))^2\bigr],$$
the infimum over all estimators $\hat H$ that are functions of the $n$ samples. It is known that
$R^*(n, S) \asymp \frac{S^2}{(n \log n)^2} + \frac{\log^2 S}{n}$ for $n \gtrsim S/\log S$.

**Problem.** In the regime $S, n \to \infty$ where the bias term $S^2/(n \log n)^2$ dominates,
determine whether the limit
$$c_{\mathrm{ent}} = \lim_{S \to \infty} \frac{n \log n}{S} \sqrt{R^*(n, S)}$$
exists and find its value (with the regime of $n = n(S)$ specified). An answer is the exact
constant, or a proof that the normalized risk has no limit together with its exact
$\liminf$ and $\limsup$.

## Background

Valiant and Valiant (2011), Jiao, Venkat, Han and Weissman (2015) and Wu and Yang (2016) showed
that the entropy of a distribution on $S$ symbols can be estimated consistently from
$n \asymp S/\log S$ samples, far below the $\Theta(S)$ needed by the plug-in estimator, and pinned
down the minimax rate up to constant factors. The optimal estimators use best polynomial
approximation of $-x\log x$ on small probabilities, and the matching lower bounds use
moment-matching priors. The constants in both bounds come from Chebyshev / best-approximation
constants and do not match, so the exact leading constant is open. The neighbouring catalog
entry `minimax-kl-large-alphabet` asks for the exact minimax constant of distribution estimation
(not functional estimation) in KL risk.

**Related questions (from the source).**
- *Rényi entropy.* For $H_\alpha(P) = \frac{1}{1-\alpha} \ln \sum_i P_i^\alpha$ with non-integer
  $\alpha > 1$ (e.g. $\alpha = 3/2$), close the polynomial-order gap in sample complexity between
  $O(S/\log S)$ and the known lower bounds, or determine the exact exponent $\gamma(\alpha)$.
- *Continuous functionals.* For mutual information $I(X; Y)$ and differential entropy of
  $d$-dimensional $\beta$-Hölder densities, establish the exact minimax rate without extraneous
  polylogarithmic factors and clarify the boundary behaviour on compact support.

## What is known

- **Sublinear sample complexity for entropy:** $n \asymp S/\log S$ samples are necessary and
  sufficient, with minimax quadratic risk $\asymp \frac{S^2}{(n \log n)^2} + \frac{\log^2 S}{n}$
  (Valiant and Valiant 2011; Jiao, Venkat, Han and Weissman 2015; Wu and Yang 2016). The leading
  constant is known only within constant factors (source).
- **Rényi entropy:** for integer $\alpha \ge 2$ the sample complexity is $n \asymp S^{1 - 1/\alpha}$
  (Acharya, Orlitsky, Suresh and Tyagi 2017). For non-integer $\alpha > 1$ best-polynomial
  approximation estimators achieve $n = O(S/\log S)$, while lower bounds remain strictly smaller
  than $S/\log S$, e.g. $\Omega(S^{1-1/\alpha})$ or improved fractional-power bounds (source).
- **Continuous densities:** the minimax rate of differential entropy estimation for $\beta$-smooth
  densities is known up to logarithmic factors (Han, Jiao, Weissman and Wu 2020); dimension-dependent
  rates for smoothed mutual information are due to Goldfeld, Greenewald, Polyanskiy and Weed (2020).
- **Pitfalls:** plug-in estimators fail in the sublinear regime $n \asymp S/\log S$, with
  $\Theta(S/n)$ bias. Lower bounds rely on moment-matching priors (Le Cam / fuzzy hypotheses), and
  the non-analyticity of $x^\alpha$ at $0$ makes integer $\alpha$ (exact unbiased U-statistics)
  behave completely differently from non-integer $\alpha$ (source).

## References

- G. Valiant and P. Valiant, "Estimating the unseen: An n/log(n)-sample estimator for entropy and
  support size," STOC, 2011.
- Y. Wu and P. Yang, "Minimax rates of entropy estimation on large alphabets via best polynomial
  approximation," IEEE Trans. Inf. Theory, 2016.
- J. Acharya, A. Orlitsky, A. T. Suresh, and H. Tyagi, "Estimating Rényi entropy of discrete
  distributions," IEEE Trans. Inf. Theory, 2017.
- Y. Han, J. Jiao, T. Weissman, and Y. Wu, "Optimal rates of entropy estimation over Lipschitz
  balls," Ann. Statist., 2020.
