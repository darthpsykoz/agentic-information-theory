---
id: anytime-capacity-bsc-feedback
title: Anytime Capacity of the Binary Symmetric Channel with Feedback
summary: Controlling an unstable system over a noisy link needs codes whose estimate of every past bit keeps improving exponentially fast with delay. How fast can bits be sent at a given reliability over a binary symmetric channel with feedback? The answer is known for erasures, not for bit flips.
status: attempted
category: channel-capacity
posed_by: Anant Sahai and Sanjoy Mitter
posed_year: 2006
tags: [channel-capacity, feedback, anytime-reliability, control-over-noisy-channels, error-exponents, streaming-codes]
lean_status: pending
---

## Statement

Fix a channel $W$ used at times $t = 1, 2, \dots$ with noiseless, causal feedback of the
outputs. Message bits $B_1, B_2, \dots$, i.i.d. uniform, arrive at rate $R$ bits per channel use:
bit $B_i$ is revealed to the encoder at time $s_i = \lceil i/R \rceil$. The input at time $t$ is a
function of the bits revealed so far and of the past outputs $Y^{t-1}$. At every time $t$ the
decoder produces estimates $\hat B_i(t)$, functions of $Y^t$, of all bits with $s_i \le t$.

A rate $R$ is **achievable with anytime reliability $\alpha > 0$** if there is a constant
$K < \infty$ such that
$$\Pr\bigl[\hat B_i(t) \ne B_i\bigr] \le K \cdot 2^{-\alpha (t - s_i)}
\qquad \text{for all } i \text{ and all } t \ge s_i .$$
The **anytime capacity** is $C_{\mathrm{any}}(\alpha) = \sup\{R : R \text{ achievable with anytime
reliability } \alpha\}$.

**Problem.** For the binary symmetric channel $\mathrm{BSC}(q)$, $0 < q < 1/2$, with noiseless
feedback, determine $C_{\mathrm{any}}(\alpha)$ as a function of $\alpha > 0$. An answer is a
single-letter or otherwise computable formula with matching achievability and converse;
determining $C_{\mathrm{any}}(\alpha)$ exactly for one $q \in (0, 1/2)$ and one $\alpha > 0$ would
already be new.

## Background

Sahai and Mitter (2006) showed that anytime capacity, rather than Shannon capacity, is the right
figure of merit for control over noisy channels: an unstable scalar plant
$X_{t+1} = a X_t + U_t + W_t$ with $|a| > 1$ can be stabilized in $m$-th moment over a noisy link
essentially if and only if $C_{\mathrm{any}}(m \log_2 |a|) > \log_2 |a|$. The requirement is that
every past bit is decoded with error decaying exponentially in its delay, uniformly and
simultaneously, which is a streaming (tree-code) notion of reliability rather than a block one.
Feedback is natural here because the controller observes the plant.

The erasure channel with feedback is solved, but for the simplest channel with bit flips no exact
expression is known at any reliability level. The problem sits between the classical
fixed-blocklength reliability functions with feedback, which are themselves open (see the catalog
entry `bsc-feedback-reliability-function`), and Burnashev's variable-length exponent.

**Related questions.** (i) The same question for the AWGN channel with feedback under an
almost-sure (hard) power constraint, and under an expected power constraint. (ii) The
equivalent anytime reliability function $\alpha^*(R) = \sup\{\alpha : R < C_{\mathrm{any}}(\alpha)\}$
as $R \to 0$.

## What is known

- **Operational role.** Stabilization in $m$-th moment requires
  $C_{\mathrm{any}}(m \log_2 |a|) > \log_2 |a|$, and anytime capacity suffices for stabilization
  (Sahai–Mitter 2006; see also Tatikonda–Mitter 2004 on control under communication constraints).
- **General bounds.** $C_{\mathrm{any}}(\alpha)$ lies between the inverse of the fixed-blocklength
  random-coding/tree-code exponent and the inverse of the sphere-packing/Burnashev exponent
  (Sahai–Mitter 2006).
- **Erasure channel, solved.** For $\mathrm{BEC}(\varepsilon)$ with feedback,
  $C_{\mathrm{any}}(\alpha) = \max\{R : \alpha < E^{\mathrm{any}}_{\mathrm{BEC}}(R)\}$ in closed form,
  matched by sequential retransmission and random linear tree codes (Sahai 2008;
  Sukhavasi–Hassibi 2016).
- **AWGN.** Under an *expected* power constraint, Schalkwijk–Kailath feedback coding achieves
  infinite reliability ($\alpha = \infty$) at every $R < C(P)$; under an almost-sure power
  constraint, and for the BSC, $\alpha$ is finite (Sahai–Mitter 2006).
- **Open gap.** For $\mathrm{BSC}(q)$, $0 < q < 1/2$, and for hard-power-constrained AWGN with
  feedback, no exact expression for $C_{\mathrm{any}}(\alpha)$ is known for any $\alpha > 0$:
  in the published literature, tree-code and sequential-block achievability bounds trail the Burnashev /
  sphere-packing outer bounds, even as $R \to 0$ (Sahai–Mitter 2006; Sukhavasi–Hassibi 2016).
- **2026-12-12 attempts (unrefereed).** [gemini](../attempts/anytime-capacity-bsc-feedback/2026-12-12-gemini.md) gives a stack
  code whose anytime exponent tends to $F_3$ as $R\to0$ with a linear deficit (zero-rate constant $5L^2/(54F_3\ln2)$), with
  near-capacity slope strictly above Sahai's Thm. 3.5; [codex-new-r1-h](../attempts/anytime-capacity-bsc-feedback/2026-12-12-codex-new-r1-h.md)
  gives a short weighted-cut code. [A follow-up](../attempts/anytime-capacity-bsc-feedback/2026-12-12-claude-opus-5-5-gallager-tilt-audit.md)
  re-derived gemini's main claims (sketch) and proves that the weighted-cut code with Gallager tilt $s=\rho/(1+\rho)$, $\rho\le3$,
  contracts at rate $2^{-E_0(\rho)}$, so $\alpha^*(R)\ge E_{\mathrm{sp}}(R)$ for $R\ge E_0'(3)$ (key inequality in
  `InfoTheory.PaperProofs.AnytimeCutGallagerTilt`). Open: whether $F_3-\alpha^*(R)=\Theta(R)$ (needs a feedback
  unequal-error-protection converse).
- **Related control-theoretic tradeoffs.** Kostina and Hassibi (2019) study rate-cost tradeoffs
  in control.
- **Pitfalls.** Anytime reliability (uniform exponential decay in the delay $t - s$ for all past
  bits simultaneously) is not a block-coding error exponent, nor Burnashev's variable-length
  exponent. Expected and hard power constraints behave qualitatively differently on the AWGN
  channel.

## References

- A. Sahai and S. Mitter, "The necessity and sufficiency of anytime capacity for stabilization of
  a linear system over a noisy communication link," IEEE Trans. Inf. Theory, 2006.
- S. Tatikonda and S. Mitter, "Control under communication constraints," IEEE Trans. Autom.
  Control, 2004.
- R. T. Sukhavasi and B. Hassibi, "Linear time-invariant codes for anytime reliability," IEEE
  Trans. Inf. Theory, 2016.
- V. Kostina and B. Hassibi, "Rate-cost tradeoffs in control," IEEE Trans. Autom. Control, 2019.
