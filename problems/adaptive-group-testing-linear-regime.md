---
id: adaptive-group-testing-linear-regime
title: Optimal Rate of Adaptive Group Testing in the Linear Regime
summary: Each of many items is defective with a fixed probability, and pooled tests report whether a group contains a defective. With adaptive tests, how many tests per item are needed on average? Testing items one by one is optimal above a known threshold; below it the exact rate is unknown.
status: attempted
category: source-coding
posed_by: Peter Ungar (individual-testing threshold); Frank K. Hwang
posed_year: 1960
tags: [group-testing, adaptive-testing, linear-regime, counting-bound, combinatorial-search]
lean_status: pending
---

## Statement

Let $X_1, \dots, X_n$ be i.i.d. $\mathrm{Bern}(p)$ defectiveness indicators, $p \in (0, 1)$. A test
of a pool $S \subseteq [n]$ returns $Y = \bigvee_{i \in S} X_i$ (noiseless OR test). An
**adaptive** zero-error procedure chooses each pool as a function of the previous outcomes and
stops at a random time $T$ when $X_1, \dots, X_n$ are determined. Let $T^*_n(p)$ be the minimum
of $\mathbb{E}[T]$ over all such procedures, and
$$c^*(p) = \lim_{n \to \infty} \frac{T^*_n(p)}{n}.$$
Individual testing gives $c^*(p) \le 1$, and the counting bound gives
$c^*(p) \ge h_2(p)$, the binary entropy in bits.

**Problem.** Determine $c^*(p)$ for $p \in \bigl(0, \frac{3 - \sqrt5}{2}\bigr)$. In particular,
decide whether $c^*(p) > h_2(p)$ for every $p$ in this range, and determine $c^*(p)$ at a single
point such as $p = 0.25$ or $p = 0.2$. An answer is a closed form or an explicitly computable
characterization of $c^*(p)$, with a matching lower bound.

## Background

Group testing originated with Dorfman's pooled blood tests and is a basic model of adaptive search.
Ungar (1960) found the exact threshold above which no adaptive scheme beats testing items one at a
time. Below it, generalized binary splitting (Hwang 1972) and Dorfman-type or nested schemes give
explicit rates strictly below $1$, but none is known to be optimal, and the information-theoretic
counting bound $h_2(p)$ is not known to be attained. In the linear regime the problem can be
viewed as finding the best variable-length code for $\mathrm{Bern}(p)^n$ whose code bits are
restricted to OR queries.

The sublinear noisy non-adaptive regime is a separate catalog entry,
`noisy-group-testing-threshold`.

**Related question (Hu–Hwang–Wang conjecture; from the source).** In the combinatorial zero-error
model with exactly $d = pn$ defectives, adaptive and worst case, individual testing is conjectured
to be optimal if and only if $p \ge 1/3$. Riccio and Colbourn (2000) proved optimality for
$p \ge 1 - \log_3 2 \approx 0.36907$, and individual testing is suboptimal for $p < 1/3$; the range
$p \in [1/3, 1 - \log_3 2)$ remains open.

## What is known

- **Ungar's threshold:** in the i.i.d. probabilistic model, $c^*(p) = 1$ if and only if
  $p \ge \frac{3 - \sqrt5}{2} \approx 0.38197$ (Ungar 1960).
- **Non-adaptive contrast:** for non-adaptive testing in the linear regime, individual testing is
  optimal for *all* $p \in (0, 1)$ (Aldridge 2019, as cited in the source; see Aldridge, Johnson and
  Scarlett 2019).
- **Bounds below Ungar's threshold:** $c^*(p) \ge h_2(p)$ by counting; Hwang's (1972) generalized
  binary splitting and Dorfman/nested-splitting schemes give explicit upper bounds strictly below
  $1$. Writing $q=1-p$, the pairwise procedure achieves $(2-q^2)/(1+q)$ tests per
  item asymptotically, or $23/28\approx 0.82143$ at $p=0.25$, where
  $h_2(0.25)\approx0.81128$ (Čižikovienė and Skorniakov, Corollary 2.2).
- **Strict gap above the counting bound:** shown at moderate $p$ via Kraft/Huffman tree
  constraints, but tight lower bounds remain far below the best schemes (source).
- **Combinatorial model:** individual testing is optimal for $p \ge 1 - \log_3 2$ and suboptimal
  for $p < 1/3$ (Riccio and Colbourn 2000).
- **Pitfalls:** distinguish (i) the i.i.d. probabilistic model (threshold $(3-\sqrt5)/2$), (ii) the
  combinatorial adversarial zero-error model with $k = pn$ (conjectured threshold $1/3$), and
  (iii) the non-adaptive linear regime (solved: individual testing optimal for all $p$) (source).

## References

- U. Čižikovienė and V. Skorniakov, "[On the optimal pairwise group testing algorithm](https://arxiv.org/abs/2207.10331)," 2022 preprint.
- P. Ungar, "The cutoff point for group testing," Comm. Pure Appl. Math., 1960.
- F. K. Hwang, "A method for detecting all defective members in a population by group testing,"
  J. Amer. Statist. Assoc., 1972.
- J. Riccio and C. J. Colbourn, "Sharper bounds in adaptive group testing," Taiwanese J. Math.,
  2000.
- M. Aldridge, O. Johnson, and J. Scarlett, "Group testing: An information theory perspective,"
  Found. Trends Commun. Inf. Theory, 2019.
