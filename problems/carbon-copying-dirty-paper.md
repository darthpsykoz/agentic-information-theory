---
id: carbon-copying-dirty-paper
title: Carbon Copying onto Dirty Paper — Common-Message Capacity of the Gaussian Broadcast Channel with Distinct States
summary: A transmitter sends one common message to two receivers, each corrupted by its own interference signal that the transmitter knows in advance. Dirty-paper coding cancels a single shared interference, but with two different interferences neither can be fully removed and the exact capacity is unknown.
status: attempted
category: network-info-theory
posed_by: Ashish Khisti, Uri Erez, Amos Lapidoth and Gregory W. Wornell
posed_year: 2007
tags: [network-information-theory, broadcast-channel, channel-state, dirty-paper-coding, gelfand-pinsker, common-message]
lean_status: pending
---

## Statement

The two-receiver Gaussian **carbon-copying** channel is
$$
Y_{k,i} = X_i + S_{k,i} + Z_{k,i}, \qquad k = 1, 2,
$$
where $S_{1,i} \sim \mathcal N(0, Q_1)$, $S_{2,i} \sim \mathcal N(0, Q_2)$, $Z_{1,i} \sim \mathcal N(0, \sigma_1^2)$ and
$Z_{2,i} \sim \mathcal N(0, \sigma_2^2)$ are mutually independent and i.i.d. over time. The state sequences
$(S_1^n, S_2^n)$ are known noncausally at the transmitter and at neither receiver, so $X^n = f(M_0, S_1^n, S_2^n)$, with
average power constraint $\frac1n \sum_{i=1}^n \mathbb E[X_i^2] \le P$. A single common message $M_0$, uniform on
$\{1, \dots, 2^{nR}\}$, must be decoded by both receivers with error probability tending to $0$. Let
$C_0(P, Q_1, Q_2, \sigma_1^2, \sigma_2^2)$ be the supremum of achievable rates.

**Problem.** Determine $C_0(P, Q_1, Q_2, \sigma_1^2, \sigma_2^2)$, as a closed form or as a single-letter expression
evaluable to arbitrary precision. An exact value at any single parameter tuple with $P, Q_1, Q_2, \sigma_1^2, \sigma_2^2 > 0$
outside the limiting regimes already settled by Khisti, Erez, Lapidoth and Wornell (2007) would be progress.

## Background

Costa's dirty-paper theorem says that interference known noncausally at the transmitter costs nothing on a Gaussian
channel. With several receivers and a single shared state, $S_1 = S_2 = S$, dirty-paper coding cancels the state for all
receivers simultaneously (Kim–Sutivong–Sigurjónsson 2004; Steinberg–Shamai 2005). Khisti, Erez, Lapidoth and Wornell (2007)
asked what happens when the transmitter must send the same message to receivers that see *different* interference
signals, a "carbon copy" written onto several dirty papers. They showed that the states then cannot be cancelled
simultaneously for a common message. This is a basic obstruction to state-dependent multi-user coding, related to the
doubly dirty MAC (catalog entry `dirty-mac-independent-states`) and to the MAC with common state
(`mac-noncausal-common-state`). The state-free broadcast channel is the catalog entry `broadcast-channel`.

**Related questions.**
- The same problem with differently scaled states $S_2 = a S_1$, $a \ne 1$.
- The capacity region of the general non-degraded discrete memoryless broadcast channel
  $P(y_1, y_2 \mid x, s_1, s_2)$ with common and private messages $(M_0, M_1, M_2)$ and states known at the transmitter
  either noncausally or causally.

## What is known

- **Identical states.** For the Gaussian broadcast channel with identical state $S_1 = S_2 = S$ known noncausally at the
  transmitter, Costa's dirty-paper coding cancels $S$ completely for both private and common messages
  (Kim–Sutivong–Sigurjónsson 2004; Steinberg–Shamai 2005).
- **Distinct states.** Khisti, Erez, Lapidoth and Wornell (2007) showed that the states cannot be cancelled
  simultaneously for a common message, and established the exact capacity only in limiting regimes, e.g. high SINR, or
  independent states with large $Q$, where time-sharing wins.
- **Constant gap.** Rini and Shamai (2016) characterized the capacity of the carbon-copying channel to within a constant gap.
- **Discrete memoryless, degraded.** For the physically degraded DM broadcast channel with *causal* state, Steinberg (2005)
  proved a single-letter capacity region. For *noncausal* state he obtained inner and outer bounds that match only when
  the non-degraded receiver also knows the state (Steinberg 2005).
- **Equal noises (2026-12-12, unrefereed; independently checked).** [codex-new-r1-b](../attempts/carbon-copying-dirty-paper/2026-12-12-codex-new-r1-b.md)
  proves a genie converse showing that for independent states with $Q_1=Q_2=Q$ and equal noises, $C_0=F(Q/2)$, the
  Khisti–Erez–Lapidoth–Wornell (2007) lower bound; [a step-by-step check](../attempts/carbon-copying-dirty-paper/2026-12-12-claude-opus-5-5-kappa-genie.md)
  found no error (the $\frac14\log_2(5/4)$ gap in [gemini-b1](../attempts/carbon-copying-dirty-paper/2026-12-12-gemini-b1.md) Claim 4
  comes from that file's weaker outer bound). The check adds a weighted genie (reveal $\kappa S_1+S_2$) giving
  $C_0\le F(\sqrt{Q_1Q_2}/2)$ when $\sqrt{Q_1Q_2}/2\ge N$, and hence exact capacity $C_0=\frac14\log_2(1+P/N)$ (time sharing)
  whenever $\sqrt{Q_1Q_2}\ge2(P+N)$; time sharing is strictly suboptimal when $Q_1+Q_2<4(P+N)$. Asymmetric gaps of about
  $0.02$–$0.06$ bit and the unequal-noise case remain open.
- **Open.** Even with a single common message and independent or differently scaled finite-variance Gaussian states, the
  exact finite-SNR capacity $C_0$ is open between Costa/lattice inner bounds and outer bounds, as is the general
  non-degraded DM broadcast channel with causal or noncausal state (source entry).
- **Pitfalls.** Do not formulate the problem with identical states $S_1 = S_2 = S$: dirty-paper coding then cancels $S$ for
  both receivers, and the common-message capacity is the weaker receiver's state-free capacity
  $\frac12 \log_2(1 + P/\max\{\sigma_1^2, \sigma_2^2\})$. The open obstruction requires distinct states (Khisti et al. 2007).

## References

- Y. Steinberg, "Coding for the degraded broadcast channel with random parameters, with causal and noncausal side information," IEEE Trans. Inf. Theory, 2005.
- Y.-H. Kim, A. Sutivong, and S. Sigurjónsson, "Multiple user writing on dirty paper," Proc. IEEE ISIT, 2004.
- A. Khisti, U. Erez, A. Lapidoth, and G. W. Wornell, "Carbon copying onto dirty paper," IEEE Trans. Inf. Theory, 2007.
- S. Rini and S. Shamai, "Capacity of the carbon copying onto dirty paper channel to within a constant gap," IEEE Trans. Inf. Theory, 2016.
