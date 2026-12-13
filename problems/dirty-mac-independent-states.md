---
id: dirty-mac-independent-states
title: Capacity of the Doubly Dirty Multiple-Access Channel with Independent Noncausal States
summary: Two transmitters share a Gaussian channel corrupted by two strong interference signals, each known in advance to only one transmitter. Lattice codes come within 0.167 bit of an upper bound while random binning fails badly, but the exact sum capacity is still unknown.
status: attempted
category: network-info-theory
posed_by: Tal Philosof and Ram Zamir
posed_year: 2009
tags: [network-information-theory, multiple-access-channel, channel-state, dirty-paper-coding, lattice-codes, gelfand-pinsker]
lean_status: pending
---

## Statement

The two-user Gaussian **doubly dirty multiple-access channel** is
$$Y_i = X_{1,i} + X_{2,i} + S_{1,i} + S_{2,i} + Z_i,$$
where $Z_i \sim \mathcal{N}(0, N)$, $S_{1,i} \sim \mathcal{N}(0, Q_1)$ and $S_{2,i} \sim \mathcal{N}(0, Q_2)$
are i.i.d. and mutually independent. The state sequence $S_1^n$ is known noncausally to transmitter 1
only and $S_2^n$ to transmitter 2 only, so $X_k^n = f_k(M_k, S_k^n)$, with
$\frac1n \sum_{i=1}^n \mathbb{E}[X_{k,i}^2] \le P_k$. The decoder observes only $Y^n$ and must recover
both independent uniform messages $(M_1, M_2)$ with error probability tending to $0$. Let
$C_{\mathrm{sum}}(P_1, P_2, Q_1, Q_2, N)$ be the sum capacity.

In the symmetric strong-interference regime define
$$C_\infty(P, N) = \liminf_{Q \to \infty} C_{\mathrm{sum}}(P, P, Q, Q, N).$$

**Problem.** Determine $C_\infty(P, N)$ exactly as a function of $P/N$, as a closed form or a
single-letter expression evaluable to arbitrary precision. It is known that $C_\infty(P, N)$ is within
$0.167$ bit of the outer bound $\frac12 \log_2(1 + P/N)$; an exact value at any single finite SNR
would be progress.

## Background

With a single user, Costa (1983) showed that interference known noncausally at the encoder costs
nothing. With two users and *distributed* state knowledge, each encoder can pre-cancel only its own
state, and random Gel'fand–Pinsker binning with Gaussian auxiliaries $U_k = X_k + \alpha_k S_k$ loses
heavily as the states grow, because neither encoder's binning cancels the other's state. Philosof and
Zamir (2009) showed that this "loss of single-letter characterization" is real: for the noiseless binary
doubly dirty MAC, linear codes achieve capacity, and the best single-letter random-coding schemes do not.
Philosof, Zamir, Erez and Khisti (2011) brought the same idea to the Gaussian channel with nested
lattice codes, which align the two state contributions.

This entry concerns independent states known at different encoders. The catalog entry
`mac-noncausal-common-state` treats a common state known at both encoders.

**Related questions.** (i) The full capacity region for finite $(Q_1, Q_2)$ in the Gaussian case.
(ii) A characterization of the capacity region of the general discrete memoryless MAC
$P(y \mid x_1, x_2, s_1, s_2)$ with independent states $S_1, S_2$ known noncausally at encoders 1 and 2
respectively.

## What is known

- **Random binning fails (Philosof–Zamir–Erez–Khisti 2011).** Gel'fand–Pinsker random binning with
  Gaussian Costa auxiliaries $U_i=X_i+\alpha_i S_i$ gives vanishing rates as $Q\to\infty$
  at fixed $P/N$ (Sec. IV of [arXiv:0904.1892v1](https://arxiv.org/abs/0904.1892v1)).
- **Lattice strategies within 0.167 bit (Philosof–Zamir–Erez–Khisti 2011).** Nested lattice codes
  strictly beat random Gel'fand–Pinsker binning and achieve the symmetric sum capacity under strong
  interference ($Q \to \infty$) to within at most $0.167$ bit (after upper convex envelope) of their
  single-user-type outer bound $\frac12 \log_2(1 + P/N)$. The gap vanishes as SNR tends to infinity.
  The bound is also tight under sufficient power imbalance.
- **Binary doubly dirty MAC.** Philosof–Zamir (2009, Theorem 1) treat
  $Y=X_1\oplus X_2\oplus S_1\oplus S_2$ with independent fair states and no added noise.
  For independent Bernoulli noise of parameter $\varepsilon<1/2$ and expected Hamming costs
  $q_i\le1/2$, a [December 13 attempt](../attempts/dirty-mac-independent-states/2026-12-13-claude-opus-5-5-noisy-binary-capacity.md)
  gives the sum capacity as the upper concave envelope of $[h_2(q)-h_2(\varepsilon)]^+$
  on $[0,1/2]$, evaluated at $q=\min(q_1,q_2)$, where $h_2$ is binary entropy.
- **State at one transmitter (Somekh-Baruch–Shamai–Verdú 2008).** Cooperative multiple-access encoding
  with states available at one transmitter.
- **Open gap.** In the symmetric Gaussian doubly dirty MAC ($Q_1 = Q_2 = Q \to \infty$, $P_1 = P_2 = P$),
  closing the remaining finite-SNR gap of up to $0.167$ bit, and characterizing the general
  finite-$(Q_1, Q_2)$ Gaussian and discrete memoryless capacity regions, are open.
- **Low-SNR correction.** At the tangency point $s_*\approx1.65554$, the lattice bound has
  slope $\log_2(1/2+s_*)/(2s_*)\approx0.3346$ bits per unit SNR. The outer slope is
  $1/(2\ln 2)$, giving a gap of about $3.3$ dB. The [referee](../attempts/dirty-mac-independent-states/2026-12-13-claude-opus-5-5-referee-noisy-binary.md)
  confirms the correction to the $0.425$ and $2.3$ dB
  figures in [arXiv:0904.1892v1, Sec. V-B](https://arxiv.org/abs/0904.1892v1).

## References

- T. Philosof and R. Zamir, "On the loss of single-letter characterization: The dirty multiple access
  channel," IEEE Trans. Inf. Theory, 2009.
- T. Philosof, R. Zamir, U. Erez, and A. J. Khisti, "Lattice strategies for the dirty multiple access
  channel," IEEE Trans. Inf. Theory, 2011.
- A. Somekh-Baruch, S. Shamai, and S. Verdú, "Cooperative multiple-access encoding with states
  available at one transmitter," IEEE Trans. Inf. Theory, 2008.
