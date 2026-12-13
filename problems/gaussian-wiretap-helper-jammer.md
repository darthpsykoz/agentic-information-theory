---
id: gaussian-wiretap-helper-jammer
title: Secrecy Capacity of the Gaussian Wiretap Channel with a Helping Jammer
summary: A sender talks to a receiver while an eavesdropper listens, and an independent helper who knows nothing about the message transmits only to confuse the eavesdropper. At high SNR structured jamming is known to be optimal and Gaussian noise is not, but the exact secrecy capacity at finite SNR is unknown.
status: attempted
category: security-privacy
posed_by: Ender Tekin and Aylin Yener
posed_year: 2008
tags: [physical-layer-security, wiretap-channel, cooperative-jamming, helper, gaussian-channel, secure-degrees-of-freedom]
lean_status: pending
---

## Statement

A transmitter sends a uniform message $M \in \{1, \dots, 2^{nR}\}$ through a stochastic encoder
$X^n = f(M, W)$, and an independent helper sends $X_H^n = f_H(W_H)$, where the private
randomness $W$, $W_H$ and the message $M$ are mutually independent (the helper knows nothing
about $M$ and shares no key with the transmitter). Power constraints are
$\frac{1}{n} \sum_{i=1}^n \mathbb{E}[X_i^2] \le P$ and
$\frac{1}{n} \sum_{i=1}^n \mathbb{E}[X_{H,i}^2] \le P_H$. The legitimate receiver and the
eavesdropper observe
$$
Y_i = X_i + h_H X_{H,i} + N_{Y,i}, \qquad Z_i = g X_i + g_H X_{H,i} + N_{Z,i},
$$
with $N_{Y,i}, N_{Z,i}$ i.i.d. $\mathcal{N}(0, 1)$, independent of each other and of everything
else, and real gains $g, h_H, g_H$. A rate $R$ is achievable if the receiver decodes $M$ from
$Y^n$ with error probability tending to $0$ and $\frac{1}{n} I(M; Z^n) \to 0$. Let
$C_s(P, P_H, g, h_H, g_H)$ be the supremum of achievable rates.

**Problem.** Determine $C_s(P, P_H, g, h_H, g_H)$ at finite SNR. An answer is an exact formula,
or a single-letter expression computable to arbitrary precision, proved equal to $C_s$ for all
parameter values. An exact evaluation on a nondegenerate parameter family where the known
inner and outer bounds differ would be substantial progress. A related target is the optimal
jamming distribution $P_{X_H}^*$ at finite SNR (discrete, Gaussian, or structured).

## Background

Without the helper the problem is Wyner's Gaussian wiretap channel, with secrecy capacity
$\big[\frac{1}{2}\log(1 + P) - \frac{1}{2}\log(1 + g^2 P)\big]^+$, which is $0$ when $|g| \ge 1$.
Tekin and Yener (2008) showed that a helper transmitting noise (cooperative jamming) can create
positive secrecy rate. Gaussian jamming, however, saturates at high SNR. Structured jamming,
aligned so that it hurts the eavesdropper more than the receiver, does better: the optimal
secure degrees of freedom are $1/2$, and Gaussian jamming gives $0$.

The model is the $R_2 = 0$ corner of the Gaussian multiple-access wiretap channel: $C_s$ equals
the largest $R_1$ with $(R_1, 0)$ in the secrecy region of that channel with gains
$(1, h_H)$ to the receiver and $(g, g_H)$ to the eavesdropper. The catalog entry
`gaussian-mac-wiretap-channel` asks instead for the symmetric *sum* secrecy capacity, where both
users carry messages. See also `wiretap-with-feedback-capacity`.

## What is known

- **Gaussian cooperative jamming:** introduced by Tekin and Yener (2008); it gives positive
  secrecy rates where the wiretap channel alone has none, but saturates at high SNR, so it
  achieves $\mathrm{sDoF} = 0$.
- **Exact secure degrees of freedom:** He and Yener (2014) and Xie and Ulukus (2014) proved that
  at high SNR, discrete structured or real-interference-alignment jamming achieves the optimal
  $\mathrm{sDoF} = 1/2$ for generic real gains $(g, h_H, g_H)$, strictly beating every i.i.d.
  Gaussian jamming scheme.
- **Finite SNR:** Tang, Liu, Spasojević and Poor (2011) and Bassily and Ulukus derived
  discrete/Gaussian mixed-input inner bounds and genie-aided outer bounds; in general they do not match.
  On the degraded line $g\,h_H=g_H$ they do match when $g^2(1+P)\ge1$:
  $C_s=\frac12\log\frac{1+P+h_H^2P_H}{1+g^2P+g_H^2P_H}$ (Tang et al. 2011, Thm. 3 with Lemma 3). Their claim that the Sato
  bound is always tight on the degraded line is false: for $g^2(1+P)<1$ and large $P_H$ it exceeds the point-to-point
  capacity, and $C_s$ there is open (corrected 2026-12-12, [attempt](../attempts/gaussian-wiretap-helper-jammer/2026-12-12-claude-opus-5-5-degraded-line.md)).
- **Near the degraded line (2026-12-12, unrefereed).** [codex-new-r1-h](../attempts/gaussian-wiretap-helper-jammer/2026-12-12-codex-new-r1-h.md)
  treats the side $|g|>1$; [the attempt above](../attempts/gaussian-wiretap-helper-jammer/2026-12-12-claude-opus-5-5-degraded-line.md)
  treats $|g|<1$, gives a two-sided bound of width $O(d^2)$ off the line ($d=g h_H/g_H-1$), so
  $\partial C_s/\partial d|_{d=0}=Q/(1+P+Q)$ with $Q=(g_H/g)^2P_H$, and a Liu–Shamai generalized-eigenvalue upper bound
  (finite algebra in `InfoTheory.PaperProofs.GaussianHelperDegradedLine`).
- **Degenerate parameters.** For $g = h_H = g_H = 1$, the receiver's and the eavesdropper's
  outputs have the same joint distribution with $M$, so $I(M; Y^n) = I(M; Z^n)$ and Fano's
  inequality gives $C_s = 0$ for every $P, P_H$. This symmetric choice is therefore not a
  useful open benchmark; a nondegenerate one needs at least $(g, g_H) \ne \pm(1, h_H)$.
- **Pitfalls.** Gaussian jamming $X_H \sim \mathcal{N}(0, P_H)$ is provably strictly suboptimal
  at moderate to high SNR. State whether the helper shares common randomness with the
  transmitter; here it does not.

## References

- E. Tekin and A. Yener, "The general Gaussian multiple-access and two-way wiretap channels:
  Achievable rates and cooperative jamming," IEEE Trans. Inf. Theory, 2008.
- X. Tang, R. Liu, P. Spasojević, and H. V. Poor, "Interference assisted secret communication,"
  IEEE Trans. Inf. Theory, 2011.
- X. He and A. Yener, "Providing secrecy with structured codes: Tools and applications to
  two-user Gaussian channels," IEEE Trans. Inf. Theory, 2014.
- J. Xie and S. Ulukus, "Secure degrees of freedom of one-hop wireless networks," IEEE Trans.
  Inf. Theory, 2014.
