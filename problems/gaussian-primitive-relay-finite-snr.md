---
id: gaussian-primitive-relay-finite-snr
title: Finite-SNR Capacity of the Gaussian Primitive Relay Channel
summary: A source talks to a destination while a relay, hearing its own noisy copy, forwards help over a separate rate-limited pipe. With a relay link of 0.5 bit per use and both SNRs equal to 1, the capacity lies between 0.632871 and 0.707485 bits per channel use.
status: attempted
category: network-info-theory
posed_by: Thomas M. Cover and Abbas El Gamal
posed_year: 1979
tags: [network-information-theory, relay-channel, gaussian, compress-and-forward, cutset-bound]
lean_status: pending
---

## Statement

Write $C(x) := \tfrac12 \log_2(1 + x)$.

**Gaussian primitive relay channel $W_{\mathrm{GP}}(S_{12}, S_{13}, C_0)$.** A source sends a
codeword $X^n(m)$, $m \in \{1, \dots, \lfloor 2^{nR} \rfloor\}$, with average power
$\frac1n \sum_{i} X_i^2 \le P$. The destination and the relay observe
$$
Y_{1,i} = X_i + W_{1,i}, \qquad Y_{r,i} = X_i + W_{r,i},
$$
where $W_{1,i} \stackrel{\text{i.i.d.}}{\sim} \mathcal N(0, N_1)$ and
$W_{r,i} \stackrel{\text{i.i.d.}}{\sim} \mathcal N(0, N_r)$ are independent of each other and of the
message. The relay sees $Y_r^n$ and sends an index in $\{1, \dots, \lfloor 2^{nC_0} \rfloor\}$,
a function of $Y_r^n$, to the destination over an orthogonal noiseless pipe of capacity
$C_0 > 0$. The destination decodes $m$ from $Y_1^n$ and the index. Set
$S_{12} = P/N_r$ (source to relay), $S_{13} = P/N_1$ (source to destination) and
$S_{23} := 2^{2C_0} - 1$. Let $C(W_{\mathrm{GP}})$ be the operational capacity (supremum of
rates with vanishing average error probability).

The cutset bound $C_{\mathrm{CS}}^{\mathrm{GP}} = \min\{C(S_{13} + S_{12}),\ C(S_{13}) + C_0\}$
is achieved by decode-and-forward if and only if $S_{12} \ge S_{13} + S_{23} + S_{13}S_{23}$.
Outside that regime the Gaussian compress-and-forward and EGN bounds are
$$
R_{\mathrm{CF}}^{\mathrm{GP}} = C\!\Big(S_{13} + \frac{S_{12}(S_{13}+1)S_{23}}{S_{12} + (S_{13}+1)(S_{23}+1)}\Big)
\ \le\ C(W_{\mathrm{GP}})\ \le\
C_{\mathrm{EGN}}^{\mathrm{GP}} = C\!\Big(S_{13} + \frac{S_{12}(S_{13}+1)S_{23}}{(S_{13}+1)(S_{23}+1) - 1}\Big).
$$

**Problem.** Determine $C(W_{\mathrm{GP}})$ exactly for some or all
parameters $(S_{12}, S_{13}, C_0)$ with $0 < S_{12} < S_{13} + S_{23} + S_{13}S_{23}$.

**Concrete target.** At the benchmark $S_{12} = S_{13} = 1$, $C_0 = 1/2$ (so $S_{23} = 1$),
$$
R_{\mathrm{CF}}^{\mathrm{GP}} \approx 0.631517\ <\ C_{\mathrm{EGN}}^{\mathrm{GP}} = \tfrac12\log_2\tfrac83 \approx 0.707519\ <\ C_{\mathrm{CS}}^{\mathrm{GP}} = \tfrac12\log_2 3 \approx 0.792481 \text{ bits}.
$$
A [new analysis](../attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-mmse-orthogonality.md)
improves on both CF and EGN using randomized power control and an MMSE converse.
An [independent referee](../attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-referee-mmse-orthogonality.md)
checked the argument and certified the numerical bounds
$$0.632871\le C(W_{\mathrm{GP}})\le 0.707485\quad\text{bits per channel use}.$$
The exact value remains open.

## Background

The relay channel of Cover and El Gamal (1979) is the smallest network whose capacity is
unknown. Its primitive version, with an orthogonal noiseless relay-to-destination link of
rate $C_0$, isolates the core difficulty: how much a rate-limited description of a noisy
observation can help a receiver that holds a correlated observation of its own. Cover asked
for the smallest $C_0^*$ at which the relay link achieves the $C_0 = \infty$ capacity; Wu,
Barnes and Özgür (2019) answered $C_0^* = \infty$ in the Gaussian case, by an outer bound
strictly below the cutset bound. Their bound coincides with the El Gamal–Gohari–Nair
strengthened cutset bound, but a gap to the best achievable schemes remains at every finite
SNR outside the decode-and-forward regime.

The general three-node AWGN relay channel and its finite-SNR bounds are listed under Related
questions. Neighbouring catalog entries ask different questions: `relay-channel` (general
discrete memoryless relay channel; is Cover–El Gamal Theorem 7 capacity-achieving?),
`primitive-relay-channel-bsc` (primitive relay with binary symmetric components) and
`gaussian-relay-channel-capacity` (minimum energy per bit of the AWGN relay channel in the
$P \to 0$ limit, linear versus nonlinear relaying). This entry asks for the finite-SNR capacity
of the Gaussian models.

**Related questions.**
- *General AWGN relay channel $W_{\mathrm{G}}(S_{12}, S_{13}, S_{23})$:* $Y_{r,i} = g_{12}X_i + Z_{r,i}$,
  $Y_i = g_{13}X_i + g_{23}X_{r,i} + Z_{d,i}$ with independent
  $Z_{r,i}, Z_{d,i} \stackrel{\text{i.i.d.}}{\sim} \mathcal N(0,1)$, average powers $P_1, P_2$,
  $S_{12} = g_{12}^2P_1$, $S_{13} = g_{13}^2P_1$, $S_{23} = g_{23}^2P_2$ and strictly causal
  relaying $X_{r,i} = g_{r,i}(Y_r^{i-1})$. Determine $C(W_{\mathrm{G}})$ at finite SNR. At
  $S_{12} = S_{13} = S_{23} = 1$ a $0.0873$-bit gap separates achievable Gaussian schemes from
  El Gamal–Gohari–Nair Theorem 2 ($0.1024$ bits at $S = 10$). Beat EGN Theorem 2 (and
  Gohari–Kramer), or beat all time-shared Gaussian DF/CF/AF/Theorem 7/Chong–Motani schemes.
- *Single-letter achievability for $W_{\mathrm{GP}}$:* prove strict suboptimality of *all*
  single-letter Cover–El Gamal Theorem 7 rates $R_{\mathrm{Thm7}}^{\mathrm{GP}}$ at moderate
  $C_0$, e.g. $S \in [0.2, 0.5]$, $C_0 \in [0.15, 0.5]$.
- Outer bounds strictly below $C_{\mathrm{EGN}}^{\mathrm{GP}}$ for soft-output BPSK inputs.

## What is known

- **Cutset and decode-and-forward.** $C_{\mathrm{CS}}^{\mathrm{GP}} = \min\{C(S_{13}+S_{12}),\ C(S_{13}) + C_0\}$,
  tight via decode-and-forward iff $S_{12} \ge S_{13} + S_{23} + S_{13}S_{23}$ (Cover–El Gamal 1979).
- **Strengthened outer bound.** Wu, Barnes and Özgür (2019) and El Gamal, Gohari and Nair
  ([2022, Prop. 2, Eq. (29)](https://doi.org/10.1109/TIT.2022.3163647),
  [arXiv v3, Prop. 2, Eq. (30)](https://arxiv.org/abs/2101.11139v3)) established the identical outer
  bound $C_{\mathrm{EGN}}^{\mathrm{GP}} = C_{\mathrm{WBO}}$ displayed above, settling Cover's
  $C_0^* = \infty$ problem in the Gaussian case. Bai, Wu and Özgür (2023) recovered it via optimal
  transport; Liu and Özgür (2020) gave reverse-hypercontractivity bounds.
- **Compress-and-forward.** Non-time-shared Gaussian CF achieves $R_{\mathrm{CF}}^{\mathrm{GP}}$
  displayed above. Two-dimensional power-and-rate time-sharing improves on
  $R_{\mathrm{CF}}^{\mathrm{GP}}$ for symmetric $S < S_{\mathrm{crit}} \approx 0.4258$ (source entry,
  no separate citation given).
- **Randomized power control.** El Gamal, Gohari and Nair (ITW 2021 / IEEE Trans. Inf. Theory,
  July 2026) proved that the single-letter Cover–El Gamal Theorem 7 / Chong–Motani rate with
  randomized power control strictly beats deterministic time-shared CF
  $\overline{R}_{\mathrm{CF}}^{\mathrm{GP}}$.
- **Correlated noises.** The primitive Gaussian relay channel with perfectly correlated noises
  was solved via modulo quantization (Guo–Draper–Yu 2026).
- **General AWGN model.** El Gamal, Gohari and Nair (2022, Thm. 2) proved a Gaussian-optimal
  three-parameter outer bound strictly tighter than the cutset bound for all
  $S_{12}, S_{13}, S_{23} > 0$; Gohari and Kramer (2026) gave dependence-balance bounds. In the
  $P \to 0$ minimum-energy-per-bit regime, Kosut, Effros and Langberg (2024, arXiv:2401.15495)
  derived an achievable bound via rank-1 linear relaying; see the catalog entry
  `gaussian-relay-channel-capacity` for the nonlinear two-slot relay that beats $2\ln 2$ at unit
  gains.
- **Pitfalls.** Do not assume Gaussian optimality of a new single-letter outer bound without a
  full proof (e.g. doubling-rotation plus moment tightness). Naive discrete-entropy converses
  (such as $C_{\mathrm{BCR}}$) collapse to EGN Prop. 2 on continuous inputs because
  $H(X \mid Y_r, V, T_0) = +\infty$. Beating non-time-shared CF, or deterministic time-shared
  $\overline{R}_{\mathrm{CF}}^{\mathrm{GP}}$, by single-letter randomized power control is already
  known (EGN 2021/2026). Never violate strict causality in the general model ($X_{r,i}$ depends
  only on $Y_r^{i-1}$).

## References

- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," IEEE Trans. Inf. Theory, 1979.
- X. Wu, L. P. Barnes, and A. Özgür, "'The capacity of the relay channel': Solution to Cover's problem in the Gaussian case," IEEE Trans. Inf. Theory, 2019.
- A. El Gamal, A. Gohari, and C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications," IEEE Trans. Inf. Theory, 68(8), 2022.
- A. El Gamal, A. Gohari, and C. Nair, "Achievable rates for the relay channel with orthogonal receiver components," IEEE Trans. Inf. Theory, 2026.
- A. Gohari and G. Kramer, "Dependence balance and capacity bounds for multiterminal communication and wiretap channels," IEEE Trans. Inf. Theory, 2026.
- O. Kosut, M. Effros, and M. Langberg, arXiv:2401.15495, 2024.
