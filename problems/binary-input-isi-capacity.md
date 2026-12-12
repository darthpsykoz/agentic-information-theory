---
id: binary-input-isi-capacity
title: Capacity of the Binary-Input Gaussian Intersymbol Interference (Dicode) Channel
summary: Binary plus-or-minus-one signals pass through a channel that smears each symbol into the next and adds Gaussian noise, as in magnetic recording. Water-filling solves the problem for Gaussian inputs, but with binary inputs no formula is known even for the simplest two-tap dicode channel.
status: attempted
category: channel-capacity
posed_by: Shlomo Shamai (Shitz), Lawrence H. Ozarow, and Aaron D. Wyner
posed_year: 1991
tags: [channel-capacity, intersymbol-interference, finite-state-channel, binary-input, gaussian, magnetic-recording]
lean_status: pending
---

## Statement

The binary-input **dicode channel** with noise variance $\sigma^2 > 0$ is
$$Y_t = X_t - X_{t-1} + Z_t, \qquad X_t \in \{-1, +1\}, \qquad Z_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2),$$
with $X_0 = +1$ fixed (the initial symbol does not affect the limits below). Its capacity is
$$C_{\mathrm{dicode}}(\sigma^2) = \lim_{n \to \infty} \frac{1}{n} \max_{P_{X^n}} I(X^n; Y^n),$$
and its **i.u.d. information rate** is $I_{\mathrm{iud}}(\sigma^2) = \lim_{n \to \infty} \frac1n I(X^n; Y^n)$
for $X_1, X_2, \dots$ i.i.d. uniform on $\{\pm 1\}$.

**Problem.** Determine $C_{\mathrm{dicode}}(\sigma^2)$ in closed form, or by an exactly computable
characterization, for some (or every) $\sigma^2 > 0$. Even a closed form for $I_{\mathrm{iud}}(\sigma^2)$
at a single $\sigma^2 > 0$ would be new.

## Background

Intersymbol interference (ISI) is the dominant impairment in magnetic recording and in many
band-limited links. With Gaussian inputs and an average power constraint the capacity of a
finite-tap Gaussian ISI channel follows from water-filling over the channel's frequency response
(Hirt–Massey 1988). Practical systems, however, use binary signalling, and under the constraint
$X_t \in \{\pm 1\}$ water-filling does not apply. The channel is then a finite-state channel with
state $X_{t-1}$ and continuous output, its information rates are entropy rates of hidden Markov
processes, and no closed form is known even for the two-tap dicode channel. Simulation-based
methods (BCJR forward recursions) compute these rates numerically to high accuracy, and
generalized Blahut–Arimoto algorithms optimize Markov inputs, but exact answers are lacking.

See the catalog entries `finite-state-channel-capacity` (whether finite-memory inputs achieve the
capacity of finite-state channels) and `hidden-markov-entropy-rate`.

**Related questions.** (i) General finite-tap channels
$Y_t = \sum_{k=0}^{L} h_k X_{t-k} + Z_t$ with binary inputs, e.g. $Y_t = X_t + \alpha X_{t-1} + Z_t$:
determine $C_{\mathrm{ISI}}(\mathbf{h}, \sigma^2)$. (ii) Whether a finite-order Markov input
achieves $C_{\mathrm{dicode}}$. (iii) Closing the gap between dual (upper) bounds and optimized
Markov lower bounds at low-to-moderate SNR.

## What is known

- **Gaussian inputs.** For unconstrained average-power Gaussian inputs, water-filling gives the
  capacity in closed form (Hirt–Massey 1988).
- **Analytical bounds for binary inputs.** Shamai, Ozarow and Wyner (1991) derived analytical
  upper and lower bounds, including matched-filter / water-filling upper bounds and Markov lower
  bounds.
- **Numerical evaluation.** Arnold, Loeliger, Vontobel, Kavčić and Zeng (2006) computed
  $I_{\mathrm{iud}}$ numerically by simulation-based BCJR/forward recursions; Kavčić (2001) and
  Vontobel et al. (2008) optimized Markov inputs with generalized Blahut–Arimoto algorithms.
- **Analyticity.** Han and Marcus (2006) studied analyticity of the relevant entropy rates,
  including high-SNR behaviour.
- **Open gap.** Even for the dicode channel neither $I_{\mathrm{iud}}(\sigma^2)$ nor
  $C_{\mathrm{dicode}}(\sigma^2)$ has a closed form, and dual upper bounds (Arnold–Vontobel–Kavčić)
  retain a measurable gap to optimized finite-memory Markov lower bounds at low-to-moderate SNR
  (Vontobel et al. 2008).
- **Pitfalls.** Water-filling is invalid under the binary constraint $X_t \in \{\pm 1\}$.
  I.u.d. inputs are strictly suboptimal at low-to-moderate SNR, where Markov inputs gain
  noticeably by avoiding the channel's spectral nulls (Shamai–Ozarow–Wyner 1991; Vontobel et al.
  2008).

## References

- S. Shamai (Shitz), L. H. Ozarow, and A. D. Wyner, "Information rates for a discrete-time Gaussian
  channel with intersymbol interference and stationary inputs," IEEE Trans. Inf. Theory, 1991.
- D. M. Arnold, H.-A. Loeliger, P. O. Vontobel, A. Kavčić, and W. Zeng, "Simulation-based
  computation of information rates for channels with memory," IEEE Trans. Inf. Theory, 2006.
- P. O. Vontobel, A. Kavčić, D. M. Arnold, and H.-A. Loeliger, "A generalization of the
  Blahut–Arimoto algorithm to finite-state channels," IEEE Trans. Inf. Theory, 2008.
