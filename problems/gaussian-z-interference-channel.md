---
id: gaussian-z-interference-channel
title: Capacity Region of the Weak Gaussian Z-Interference Channel
summary: Two links share a Gaussian channel, but only one receiver hears interference from the other transmitter, and that interference is weak. The maximum sum rate and the corner points are known, but the curved part of the capacity region between them is not.
status: attempted
category: network-info-theory
posed_by: Max H. M. Costa
posed_year: 1985
tags: [network-information-theory, interference, z-interference-channel, gaussian, han-kobayashi]
lean_status: pending
---

## Statement

The two-user scalar **Gaussian Z-interference channel** (one-sided interference channel) is
$$Y_1 = X_1 + Z_1, \qquad Y_2 = X_2 + a X_1 + Z_2,$$
with $Z_1, Z_2 \sim \mathcal{N}(0,1)$ independent and i.i.d. over time, average power constraints
$\frac1n \sum_t \mathbb{E}[X_{i,t}^2] \le P_i$, and receiver $i$ decoding only message $i$. Assume
**weak interference**, $a \in (0, 1)$. Let $\mathcal{C}_Z(P_1, P_2, a)$ be the (operational)
capacity region and, for $\mu \ge 0$,
$$F_\mu(P_1, P_2, a) = \max\{\mu R_1 + R_2 : (R_1, R_2) \in \mathcal{C}_Z(P_1, P_2, a)\}.$$
Since $\mathcal{C}_Z$ is closed and convex, it is determined by the values $F_\mu$, $\mu \ge 0$.

For $P_1,P_2>0$, write $g=a^2$ and define
$$
\mu_S=\frac{g(1+P_1)}{1+gP_1},\qquad
\lambda_2=1+\frac{(1+P_2)(1-g)(1+\sqrt{1+P_2})^2}{gP_2^2}.
$$

**Problem.** Determine $F_\mu(P_1,P_2,a)$ for weights in the remaining window
$1/\lambda_2<\mu<\mu_S$. Matching achievability and converse at a previously
unresolved weight in this interval would give partial progress. A proof or disproof
that the Han–Kobayashi region with Gaussian inputs, power control and time-sharing equals
$\mathcal{C}_Z$ would also resolve the structural question.

## Background

The Z-interference channel is the simplest interference channel: only receiver 2 is interfered
with, by transmitter 1. It is the canonical testbed for the two-user Gaussian interference
channel, whose capacity region is open (catalog entry `gaussian-interference-channel`, which asks
for the region at all gains $(a, b)$ and notes that Gaussian Han–Kobayashi optimality is open even
for the Z-channel). The present entry isolates the one-sided weak case, where the sum capacity and
corner points are known and the open part is a single curved arc of the boundary. Costa (1985)
showed that for $a \in (0,1)$ the Gaussian Z-interference channel has the same capacity region as a
degraded two-user Gaussian interference channel.

On that arc, transmitter 1 backs off below its point-to-point rate $\frac12\log_2(1 + P_1)$ to help
receiver 2. The Han–Kobayashi inner bound, even with Gaussian inputs and time-sharing, does not
match the known outer bounds there, and it is open whether Gaussian inputs maximize the
Han–Kobayashi region or whether non-Gaussian or discrete inputs strictly beat them.

**Related questions.** (i) The slope of the boundary at Costa's corner point (see
`gaussian-interference-channel`). (ii) Whether non-Gaussian inputs strictly enlarge the
Han–Kobayashi region of the weak Gaussian Z-interference channel. (iii) The binary analogue is
settled (catalog entry `binary-symmetric-z-interference-channel`).

## What is known

- **Degraded equivalence.** For $a \in (0, 1)$ the Gaussian Z-interference channel has the same
  capacity region as a degraded two-user Gaussian interference channel (Costa 1985).
- **Strong interference.** For $a \ge 1$ the capacity region is known: both receivers can decode
  $X_1$ (Sato 1981; Costa 1985).
- **Sum capacity, settled.** For $a \in (0,1)$ the sum capacity is
  $$C_{\mathrm{sum}} = \tfrac12 \log_2(1 + P_1) + \tfrac12 \log_2\Bigl(1 + \frac{P_2}{1 + a^2 P_1}\Bigr),$$
  achieved with transmitter 1 at full rate and receiver 2 treating interference as noise
  (Sato 1978; Costa 1985; Sason 2004). Costa's entropy power inequality proves optimality of
  Gaussian treating-interference-as-noise at the sum-rate point, and for weighted sums
  $R_1 + \mu R_2$ with $\mu \le 1$ (equivalently $F_\mu$ with $\mu \ge 1$).
- **Corner point.** Costa's corner-point conjecture was settled by Polyanskiy and Wu (2016); see
  `gaussian-interference-channel` for the precise statement and alternative proofs.
- **Approximate capacity.** Han–Kobayashi schemes achieve within one bit of the capacity region
  (Etkin–Tse–Wang 2008).
- **Known weights.** Write $C(x)=\tfrac12\log_2(1+x)$. For $\mu\ge\mu_S$, Sato's point gives
  $F_\mu=\mu C(P_1)+C(P_2/(1+gP_1))$ (Sato and Kramer, as summarized in Costa–Nair–Ng 2017, §I-A(i)).
  For $0\le\mu\le1/\lambda_2$, Costa's corner gives $F_\mu=\mu C(gP_1/(1+P_2))+C(P_2)$
  (Gohari–Nair–Ng 2021, Prop. 1).
- **Open gap.** The exact slopes at both corners remain unknown, as does the optimality of
  Gaussian Han–Kobayashi coding with power control and time-sharing in the interior.
- **Pitfalls.** The cited papers weight rates as $R_1+\lambda R_2$. For $\mu>0$ this gives
  $\lambda=1/\mu$. Both known corner ranges include weights strictly between zero and one.

## References

- H. Sato, "On degraded Gaussian two-user channels," IEEE Trans. Inf. Theory, 1978.
- H. Sato, "The capacity of the Gaussian interference channel under strong interference," IEEE
  Trans. Inf. Theory, 1981.
- M. H. M. Costa, "On the Gaussian interference channel," IEEE Trans. Inf. Theory, 1985.
- I. Sason, "On achievable rate regions for the Gaussian interference channel," IEEE Trans. Inf.
  Theory, 2004.
- R. H. Etkin, D. N. C. Tse, and H. Wang, "Gaussian interference channel capacity to within one
  bit," IEEE Trans. Inf. Theory, 2008.
- M. Costa, C. Nair, and D. Ng, "[On the Gaussian Z-interference channel](https://davidng-dn.github.io/papers/gaussian_z_ita.pdf)," ITA, 2017.
- A. Gohari, C. Nair, and D. Ng, "[An information inequality motivated by the Gaussian Z-interference channel](https://davidng-dn.github.io/papers/gaussian_z_inequality.pdf)," Proc. IEEE ISIT, pp. 2744–2749, 2021.
