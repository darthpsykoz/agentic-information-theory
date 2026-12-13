---
id: gaussian-mac-wiretap-channel
title: Secrecy Capacity Region of the Two-User Gaussian Multiple-Access Wiretap Channel
summary: Two transmitters send confidential messages to one receiver while an eavesdropper listens. Cooperative jamming and structured codes help, and the high-SNR secure degrees of freedom are known to be 2/3, but the exact secrecy capacity at finite SNR is unknown, even for symmetric channel gains.
status: attempted
category: security-privacy
posed_by: Ender Tekin and Aylin Yener
posed_year: 2008
tags: [security-privacy, wiretap-channel, multiple-access-channel, physical-layer-security, cooperative-jamming, secure-degrees-of-freedom]
lean_status: pending
---

## Statement

Two independent transmitters send messages $M_1, M_2$, uniform on $\{1, \dots, 2^{nR_1}\}$ and
$\{1, \dots, 2^{nR_2}\}$, over the Gaussian multiple-access wiretap channel (MAC-WT)
$$Y_i = h_1 X_{1,i} + h_2 X_{2,i} + Z_{Y,i}, \qquad Z_i = g_1 X_{1,i} + g_2 X_{2,i} + Z_{Z,i},$$
where $Y$ is the legitimate receiver's output, $Z$ is the eavesdropper's, the noises $Z_{Y,i}, Z_{Z,i}$
are i.i.d. $\mathcal{N}(0, 1)$ and independent, and transmitter $k$ uses a (possibly randomized)
encoder $X_k^n = f_k(M_k, W_k)$ with private randomness $W_k$ and $\frac1n \sum_{i=1}^n
\mathbb{E}[X_{k,i}^2] \le P_k$. A rate pair is achievable if the receiver decodes $(M_1, M_2)$ from
$Y^n$ with error probability tending to $0$ and the joint secrecy condition
$\frac1n I(M_1, M_2; Z^n) \to 0$ holds. Let $\mathcal{C}_s^{\mathrm{MAC}}(P_1, P_2, \mathbf{h}, \mathbf{g})$
be the closure of the achievable rate pairs.

**Problem.** Determine $\mathcal{C}_s^{\mathrm{MAC}}(P_1, P_2, \mathbf{h}, \mathbf{g})$ at finite SNR.
The central target is the **symmetric sum secrecy capacity**
$$C_{s,\mathrm{sum}}(P, g) = \max\{R_1 + R_2 : (R_1, R_2) \in \mathcal{C}_s^{\mathrm{MAC}}(P, P, (1, 1), (g, g))\},$$
i.e. $h_1 = h_2 = 1$, $g_1 = g_2 = g$, $P_1 = P_2 = P$. An answer is an exact formula or a
single-letter expression evaluable to arbitrary precision, for some nontrivial $(P, g)$ with $g \ne 0$.

## Background

Tekin and Yener (2008) introduced the Gaussian MAC wiretap channel and showed that *cooperative
jamming*, in which a user transmits noise to confuse the eavesdropper (even with $R_2 = 0$), strictly
enlarges the secrecy rate of the other user. At high SNR the problem was resolved in the
degrees-of-freedom sense: Gaussian inputs are strictly suboptimal, and real interference alignment
with structured discrete inputs achieves the optimal sum secure degrees of freedom. At finite SNR, the
gap between the best inner and outer bounds remains.

This is the multi-sender counterpart of the catalog entry `multi-receiver-wiretap-channel`, which
concerns the multi-receiver (broadcast) wiretap channel.

**Related questions.** (i) The full secrecy capacity region at finite SNR for general gains.
(ii) The same questions under strong secrecy, $I(M_1, M_2; Z^n) \to 0$.

## What is known

- **Cooperative jamming (Tekin–Yener 2008).** Cooperative jamming strictly enlarges the secrecy rate
  of user 1, even when user 2 has $R_2 = 0$ and only sends noise.
- **Exact sum secure DoF (Bagherikaram–Motahari–Khandani 2010; Xie–Ulukus 2014).** At high SNR
  Gaussian inputs are strictly suboptimal, and real interference alignment (discrete structured
  inputs) achieves the exact sum secure degrees of freedom $\mathrm{sDoF} = 2/3$ for generic channel
  gains $h_i, g_i$, matching the Xie–Ulukus outer bound $2/3$.
- **Structured codes (He–Yener 2014).** Tools for providing secrecy with structured codes in two-user
  Gaussian channels.
- **Open gap.** The finite-SNR secrecy capacity region, and even the symmetric sum secrecy capacity
  for $h_1 = h_2 = 1$, $g_1 = g_2 = g$, $P_1 = P_2 = P$, lies between Gaussian / cooperative-jamming /
  structured inner bounds and genie / Markov outer bounds.
- **Pitfalls.** Gaussian signaling achieves $\mathrm{sDoF} = 0$ at high SNR when $g_1, g_2 \ne 0$ (the
  sum secrecy rate saturates as $P \to \infty$), whereas structured codes achieve $\mathrm{sDoF} = 2/3$.
  So Gaussian inputs are provably very suboptimal at moderate to high SNR.

## References

- E. Tekin and A. Yener, "The Gaussian multiple access wire-tap channel," IEEE Trans. Inf. Theory,
  2008.
- X. He and A. Yener, "Providing secrecy with structured codes: Tools and applications to two-user
  Gaussian channels," IEEE Trans. Inf. Theory, 2014.
- J. Xie and S. Ulukus, "Secure degrees of freedom of one-hop wireless networks," IEEE Trans. Inf.
  Theory, 2014.
