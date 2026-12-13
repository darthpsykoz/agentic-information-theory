---
id: optical-intensity-channel-capacity
title: Capacity of the Free-Space Optical Intensity Channel at Finite SNR
summary: In optical wireless links the transmitted signal is a light intensity, so it must be nonnegative and its average is limited, and Gaussian noise is added at the receiver. The best input is discrete and the capacity is known asymptotically, but no exact formula is known at moderate signal-to-noise ratio.
status: attempted
category: channel-capacity
posed_by: Amos Lapidoth, Stefan M. Moser, and Michèle A. Wigger
posed_year: 2009
tags: [channel-capacity, optical-communications, intensity-modulation, gaussian-channel, peak-power, discrete-input]
lean_status: pending
---

## Statement

The discrete-time **optical intensity channel** (intensity modulation with direct detection,
IM-DD) is
$$Y = X + Z, \qquad Z \sim \mathcal{N}(0, \sigma^2), \qquad X \ge 0,$$
with $X$ independent of $Z$. Two constraint sets are standard:

- **Model A (average intensity only):** $\mathbb{E}[X] \le \mathcal{E}$. Capacity
  $C_A(\mathcal{E}/\sigma) = \sup\{ I(X; Y) : X \ge 0,\ \mathbb{E}[X] \le \mathcal{E} \}$.
- **Model B (peak and average):** $0 \le X \le A$ and $\mathbb{E}[X] \le \alpha A$, $\alpha \in (0, 1]$.
  Capacity $C_B(A/\sigma, \alpha) = \max\{ I(X; Y) : 0 \le X \le A,\ \mathbb{E}[X] \le \alpha A \}$.

(By scaling, the capacities depend only on the ratios shown.)

**Problem.** Determine an exact expression for $C_A(\mathcal{E}/\sigma)$, or for
$C_B(A/\sigma, \alpha)$, at finite signal-to-noise ratio: a closed form, or an exactly computable
characterization with matching upper and lower bounds, valid on an open range of SNR (for
example $\mathcal{E}/\sigma \in [0.5, 10]$), or at any single nontrivial operating point.

## Background

Free-space optical and visible-light links modulate the intensity of a light source and detect it
with a photodiode. In the thermal-noise-limited regime this gives an additive Gaussian channel
whose input is an intensity: it must be nonnegative, and eye safety and power consumption bound
its mean (and the device its peak). The constraint is linear in $X$, unlike the quadratic power
constraint of radio channels, which changes the capacity and the shape of the optimal input.
Capacity-achieving inputs are discrete, as in Smith's amplitude-constrained AWGN channel, and the
capacity is known only asymptotically at high and low SNR.

See the catalog entries `amplitude-constrained-awgn-support` (support size of the symmetric
peak-constrained AWGN input) and `poisson-channel-discrete-capacity` (the photon-counting optical
channel).

**Related questions.** (i) The exact support cardinality $K^*(A, \alpha)$ of the optimal Model B
input as a function of $(A/\sigma, \alpha)$, and its growth law as $A/\sigma \to \infty$. (ii) The
location of the optimal mass points in Model A.

## What is known

- **Discreteness of optimal inputs.** Under peak and average constraints the capacity-achieving
  distribution is discrete with finite support; under the average constraint alone
  ($X \ge 0$, $\mathbb{E}[X] \le \mathcal{E}$) it is discrete with countably infinite support and a
  mass point at $0$ (Chan–Hranilovic–Kschischang 2005).
- **Asymptotics.** Lapidoth, Moser and Wigger (2009) derived duality upper bounds and lower bounds
  that match asymptotically at high SNR and at low SNR. At high SNR,
  $C_A(\mathcal{E}) = \frac12 \log_2 \frac{e \mathcal{E}^2}{2\pi \sigma^2} + o(1)$ for Model A, and
  $C_B = \frac12 \log_2 \frac{A^2}{2\pi e \sigma^2} + o(1)$ for Model B with $\alpha = 1/2$.
- **Finite-SNR bounds.** Farid and Hranilovic (2010) gave capacity bounds for the wireless optical
  intensity channel; Thangaraj–Kramer–Böcherer (2017) and Dytso–Poor–Shamai (2019–2020) tightened
  finite-SNR bounds and support-size upper bounds.
- **MIMO.** Moser, Mylonakis, Wang and Wigger (2018) gave asymptotic capacity results for MIMO
  optical intensity channels.
- **Computability and binary regime (2026-12-12, unrefereed).** [codex-new-r1-b](../attempts/optical-intensity-channel-capacity/2026-12-12-codex-new-r1-b.md)
  shows the capacity is computable in principle, that on-off keying is optimal in Model B for $R=A/\sigma\le2$, and an
  $e^{-C'R}$ approach rate. [A follow-up](../attempts/optical-intensity-channel-capacity/2026-12-12-claude-opus-5-5-dual-brackets.md)
  found no error in it and proves on-off keying on $\{0,R\}$ with $P(R)=\min(\alpha,1/2)$ is Model-B optimal for every duty
  cycle $\alpha$ when $R\le\sqrt{2\pi}\approx2.507$ (sketch to $2.92$; numerically the threshold is $3.332$ for $\alpha\ge1/2$,
  matching Sharma–Shamai, rising as $\alpha\to0$). For Model A it reduces the dual upper bound to a finite check and gives
  floating-point brackets $C(0.5)\in[0.52973,0.52977]$, $C(1)\in[0.85996,0.85999]$, $C(2)\in[1.33128,1.33134]$,
  $C(4)\in[1.95232,1.95238]$ bits (not interval-certified), against a $0.56$–$0.82$-bit gap in closed-form bounds.
  See also [gemini-b1](../attempts/optical-intensity-channel-capacity/2026-12-12-gemini-b1.md).
- **Open gap.** At moderate SNR ($\mathcal{E}/\sigma \in [0.5, 10]$) a measurable gap remains between
  the best closed-form lower and upper bounds (e.g. Lapidoth–Moser–Wigger duality bounds versus
  exponential/truncated-Gaussian EPI lower bounds), and no exact capacity or support-point count
  law is known.
- **Pitfalls.** The optical constraint is linear ($\mathbb{E}[X] \le \mathcal{E}$, $X \ge 0$), not
  quadratic as in electrical AWGN ($\mathbb{E}[X^2] \le P$), so naive half-Gaussian intuition fails:
  high-SNR capacity loses $\frac12 \log_2(2\pi/e)$ relative to it (Lapidoth–Moser–Wigger 2009). Li
  (Dec. 2026) resolved the high-amplitude $A^{4/3}$ support-size asymptotics for the *symmetric*
  peak-only AWGN channel; the asymmetric peak-and-average optical support asymptotics remain open.

## References

- A. Lapidoth, S. M. Moser, and M. A. Wigger, "On the capacity of free-space optical intensity
  channels," IEEE Trans. Inf. Theory, 2009.
- T. H. Chan, S. Hranilovic, and F. R. Kschischang, "Capacity-achieving probability measure for
  conditionally Gaussian channels with bounded inputs," IEEE Trans. Inf. Theory, 2005.
- A. A. Farid and S. Hranilovic, "Capacity bounds for wireless optical intensity channels with
  Gaussian noise," IEEE Trans. Inf. Theory, 2010.
- S. M. Moser, M. Mylonakis, L. Wang, and M. Wigger, "Asymptotic capacity results for MIMO wireless
  optical communication," Proc. IEEE ISIT, 2018.
