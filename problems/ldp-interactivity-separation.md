---
id: ldp-interactivity-separation
title: Interactive versus Non-Interactive Local Differential Privacy for Natural Testing Tasks
summary: Under local differential privacy each user randomizes their own data before sharing it. Letting users see earlier messages helps exponentially for some contrived problems and not at all for basic distribution estimation. For natural tasks such as independence testing, how many extra samples non-interactive protocols need is unknown.
status: attempted
category: security-privacy
posed_by: Matthew Joseph, Jieming Mao, Seth Neel and Aaron Roth
posed_year: 2019
tags: [local-differential-privacy, interactivity, hypothesis-testing, independence-testing, sample-complexity, round-complexity]
lean_status: pending
---

## Statement

An **$\varepsilon$-LDP randomizer** on a finite set $\mathcal{X}$ is a channel
$Q : \mathcal{X} \to \mathcal{Z}$ with $Q(z \mid x) \le e^{\varepsilon} Q(z \mid x')$ for all
$x, x' \in \mathcal{X}$ and all $z$. Users $i = 1, \dots, n$ each hold one sample $X_i$, drawn
i.i.d. from an unknown $P$, and all parties share public randomness $U$.

- A **non-interactive** (NI) protocol fixes, as functions of $U$ only, randomizers
  $Q_1, \dots, Q_n$; user $i$ releases $Z_i \sim Q_i(\cdot \mid X_i)$.
- A **sequentially interactive** (SI) protocol lets user $i$ speak once, in order, with a
  randomizer $Q_i$ chosen as a function of $U$ and $Z_1, \dots, Z_{i-1}$.

The analyst outputs a decision from $(U, Z_1, \dots, Z_n)$.

**Independence testing.** Let $\mathcal{X} = [k] \times [k]$ and $X_i = (A_i, B_i) \sim P_{AB}$.
A test must accept with probability at least $2/3$ when $P_{AB} = P_A \otimes P_B$, and reject with
probability at least $2/3$ when $P_{AB}$ is at total-variation distance at least $\alpha$ from
every product distribution. Let $n_{\mathrm{NI}}(k, \alpha, \varepsilon)$ and
$n_{\mathrm{SI}}(k, \alpha, \varepsilon)$ be the least $n$ for which an NI, respectively SI,
protocol succeeds.

**Problem.** Determine $n_{\mathrm{NI}}(k, \alpha, \varepsilon)$ and $n_{\mathrm{SI}}(k, \alpha, \varepsilon)$
up to constant factors for all $k \ge 2$, $\alpha \in (0, 1)$ and $\varepsilon \in (0, 1]$. In
particular, decide whether $n_{\mathrm{NI}} / n_{\mathrm{SI}}$ is bounded by an absolute
constant, or exhibit a regime where it grows polynomially in $k$ or $1/\alpha$.

## Background

In the local model of differential privacy each user's data passes through a private channel
before anyone sees it, and protocols differ in how much users may react to earlier messages. Duchi, Jordan and Wainwright
(2018) showed that for basic distribution estimation, adaptivity gives no asymptotic gain. Joseph,
Mao, Neel and Roth (2019) showed that for an engineered tree-based testing problem it gives an
exponential gain. Where natural information-theoretic tasks fall between these extremes is the
question here. The catalog entry `ldp-minimax-kl-sharp` asks for sharp constants in
non-interactive LDP estimation; this entry asks for the value of interaction.

**Related questions.** (i) The same comparison for closeness testing of two unknown distributions
on $[k]$, and for high-dimensional sparse linear regression. (ii) **Fully interactive** protocols,
in which users may speak in several rounds (each user's whole output remaining $\varepsilon$-LDP):
the gap between $n_{\mathrm{SI}}$ and the $r$-round sample complexity, and the least number of
rounds $r$ that matches full interactivity.

## What is known

- **No gain for basic estimation:** Duchi, Jordan and Wainwright (2018) proved sharp minimax rates
  for one-dimensional mean estimation and discrete distribution estimation, showing that
  adaptivity gives no asymptotic speedup for basic $\ell_1/\ell_2$ distribution estimation.
- **Exponential separation for an engineered task:** Joseph, Mao, Neel and Roth (2019) proved an
  exponential separation between sequentially interactive and non-interactive LDP for a
  tree-based hypothesis-testing problem.
- **Polynomial separations for natural tasks:** Duchi and Rogers (2019), Acharya, Canonne,
  Freitag and Tyagi (2021) and Daniely and Feldman (2019) proved polynomial separations for
  natural testing and convex optimization tasks.
- **Open:** for independence testing on $[k] \times [k]$, closeness testing on $[k]$ and
  high-dimensional sparse regression, the exact minimax gap between non-interactive, sequentially
  interactive and $r$-round protocols is open.
- **Pitfalls.** Distinguish sequential interactivity (each user speaks once, seeing earlier
  messages) from full interactivity (users may speak in several rounds); Joseph et al. (2020)
  showed that even these two can separate.

## References

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, "Minimax optimal procedures for locally
  private estimation," J. Amer. Statist. Assoc., 2018.
- M. Joseph, J. Mao, S. Neel, and A. Roth, "The role of interactivity in local differential
  privacy," FOCS, 2019.
- J. C. Duchi and R. Rogers, "Lower bounds for locally private estimation via communication
  complexity," COLT, 2019.
- J. Acharya, C. L. Canonne, C. Freitag, and H. Tyagi, "Test without trust: Optimal locally
  private distribution testing," AISTATS, 2021.
