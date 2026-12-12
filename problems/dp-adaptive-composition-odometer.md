---
id: dp-adaptive-composition-odometer
title: Optimal Fully Adaptive Composition for Approximate Differential Privacy
summary: Running many private analyses on the same data adds up their privacy losses. When the privacy levels are fixed in advance the exact total is known, though hard to compute. When each level is chosen on the fly from earlier results, the best possible running privacy bound for approximate differential privacy is not known.
status: attempted
category: security-privacy
posed_by: Ryan Rogers, Aaron Roth, Jonathan Ullman and Salil Vadhan
posed_year: 2016
tags: [differential-privacy, composition, privacy-odometer, privacy-filter, hypothesis-testing, privacy-accounting]
lean_status: pending
---

## Statement

A randomized mechanism $\mathcal{M}$ is **$(\varepsilon, \delta)$-differentially private** if
$\Pr[\mathcal{M}(D) \in S] \le e^{\varepsilon} \Pr[\mathcal{M}(D') \in S] + \delta$ for all
neighboring datasets $D, D'$ and all measurable $S$. In **fully adaptive composition** an
analyst interacts with a dataset $D$ in rounds $i = 1, 2, \dots$: in round $i$ it chooses, as a
function of the outputs $y_1, \dots, y_{i-1}$ seen so far, a mechanism $\mathcal{M}_i$ together
with its privacy parameters $(\varepsilon_i, \delta_i)$, such that $\mathcal{M}_i$ is
$(\varepsilon_i, \delta_i)$-DP, and receives $y_i = \mathcal{M}_i(D)$. It may stop at any time.

For a fixed target $\delta_g > 0$, a **privacy odometer** is a function
$U_{\delta_g}$ of finite parameter sequences such that, for every adaptive analyst, the released
transcript satisfies, simultaneously for all times $t$, the guarantee
$(U_{\delta_g}((\varepsilon_i, \delta_i)_{i \le t}), \delta_g)$-DP in the sense of Rogers, Roth,
Ullman and Vadhan (2016): with probability at least $1 - \delta_g$ over the transcript, the
privacy loss of the first $t$ outputs between any pair of neighbors is at most
$U_{\delta_g}$ evaluated on the parameters realized up to time $t$, for every $t$. For
comparison, let $\mathrm{OPT}_{\delta_g}((\varepsilon_i, \delta_i)_{i \le t})$ be the optimal
$\varepsilon$ for $k = t$ mechanisms with these parameters fixed in advance (the exact optimal
composition of Kairouz, Oh and Viswanath for homogeneous parameters, and of Murtagh and Vadhan
for heterogeneous ones).

**Problem.** Determine the optimal odometer for approximate $(\varepsilon, \delta)$-DP: find a
valid odometer whose bound is smallest, together with a matching lower bound, up to a factor
$1 + o(1)$ in the regime $\max_i \varepsilon_i \to 0$. In particular, determine the exact factor
by which the optimal fully adaptive odometer must exceed $\mathrm{OPT}_{\delta_g}$ on the realized
parameters. An answer is an odometer with a proof of validity and a proof that no valid odometer
is smaller by more than a $1 + o(1)$ factor.

## Background

Composition theorems are the accounting backbone of differential privacy. Kairouz, Oh and
Viswanath (2015) found the exact optimal composition for $k$ mechanisms with identical parameters
fixed in advance, using a hypothesis-testing view of privacy. For heterogeneous parameters the
exact optimum is well defined but #P-hard to compute. In practice, analysts choose privacy
budgets on the fly from earlier results. Rogers, Roth, Ullman and Vadhan (2016) introduced
*privacy filters*, which stop the interaction before a fixed budget is exceeded, and *privacy
odometers*, which report a running bound on the privacy spent. The question is how much fully
adaptive accounting must lose relative to composition with parameters fixed in advance.

**Related questions.** (i) Sharp closed-form upper and lower bounds on the optimal composed
privacy curve $\delta(\varepsilon)$ for heterogeneous $(\varepsilon_i, \delta_i)$ fixed in advance,
tightening advanced composition and Rényi-DP or zCDP conversions without losing constant
factors, and without numerical FFT convolution. (ii) The same questions for composition of exact
hypothesis-testing tradeoff curves $f_i$ ($f$-DP, Dong, Roth and Su 2022).

## What is known

- **Homogeneous, non-adaptive parameters:** Kairouz, Oh and Viswanath (2015) derived the exact
  optimal $(\varepsilon, \delta)$ composition region for $\varepsilon_i = \varepsilon$,
  $\delta_i = \delta$.
- **Heterogeneous parameters:** Murtagh and Vadhan (2016) proved that computing the exact optimal
  composition is #P-hard, and gave an FPTAS achieving a $(1 + \eta)$ approximation; later
  accountants based on FFT and the privacy loss distribution are faster (Koskela, Jälkö and
  Honkela 2020; Gopi, Lee and Wutschitz 2021).
- **Fully adaptive parameters:** Whitehouse, Ramdas, Rogers and Wu (2023) closed the filter gap
  for Rényi DP and zCDP. Optimal approximate $(\varepsilon, \delta)$-DP odometers still pay strict
  constant or logarithmic penalties over non-adaptive composition.
- **Pitfalls.** Do not claim that homogeneous adaptive composition is open: Kairouz, Oh and
  Viswanath (2015) solved it. Do not expect exact polynomial-time computation of heterogeneous
  composition: Murtagh and Vadhan (2016) proved it #P-hard.

## References

- P. Kairouz, S. Oh, and P. Viswanath, "The composition theorem for differential privacy," IEEE
  Trans. Inf. Theory, 2015.
- J. Murtagh and S. Vadhan, "The complexity of computing the optimal composition of differential
  privacy," TCC, 2016.
- J. Dong, A. Roth, and W. J. Su, "Gaussian differential privacy," J. R. Stat. Soc. B, 2022.
- J. Whitehouse, A. Ramdas, R. Rogers, and Z. S. Wu, "Fully-adaptive composition in differential
  privacy," ICML, 2023.
