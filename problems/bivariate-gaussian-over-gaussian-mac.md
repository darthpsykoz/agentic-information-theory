---
id: bivariate-gaussian-over-gaussian-mac
title: Minimum Distortion for Sending a Bivariate Gaussian over a Gaussian Multiple-Access Channel
summary: Two transmitters see correlated Gaussian signals and send them over a shared noisy channel so a receiver can estimate both. Sending the raw signals is optimal at low signal-to-noise ratio, but above a threshold the least achievable error is unknown, and the same holds for broadcasting.
status: attempted
category: network-info-theory
posed_by: Amos Lapidoth and Stephan Tinguely
posed_year: 2010
tags: [network-information-theory, joint-source-channel-coding, gaussian-mac, gaussian-broadcast-channel, correlated-sources, hybrid-digital-analog]
lean_status: pending
---

## Statement

Let $\{(S_{1,t}, S_{2,t})\}_{t \ge 1}$ be i.i.d. pairs of zero-mean, unit-variance jointly
Gaussian random variables with correlation coefficient $\rho \in (0, 1)$. Encoder $i \in \{1, 2\}$
observes $S_i^n = (S_{i,1}, \dots, S_{i,n})$ and maps it to a channel input $X_i^n = f_i(S_i^n)$
satisfying the average power constraint $\frac{1}{n} \sum_{t=1}^n \mathbb{E}[X_{i,t}^2] \le P$.
The channel is the symmetric Gaussian multiple-access channel
$$Y_t = X_{1,t} + X_{2,t} + Z_t, \qquad Z_t \text{ i.i.d. } \mathcal{N}(0, N),$$
used once per source pair (matched bandwidth). The decoder forms estimates
$(\hat{S}_1^n, \hat{S}_2^n) = g(Y^n)$. A distortion $D$ is **achievable** if for some $n$ there are
encoders and a decoder with
$$\frac{1}{n} \sum_{t=1}^n \mathbb{E}\bigl[(S_{i,t} - \hat{S}_{i,t})^2\bigr] \le D \quad \text{for both } i = 1, 2.$$
Let $D^*(P, N, \rho)$ be the infimum of achievable distortions.

**Problem.** Determine $D^*(P, N, \rho)$ in closed form (or as a single-letter optimization)
for every $P/N > \rho/(1 - \rho^2)$, the regime in which it is not known. A concrete test
case is $\rho = 1/2$, $P/N = 5$: determine $D^*(5, 1, 1/2)$.

## Background

For a single Gaussian source over a point-to-point Gaussian channel, separation is optimal and
so is uncoded transmission (Goblick 1965). In networks neither holds. Over the Gaussian MAC,
scaling each source and sending it uncoded, $X_i = \sqrt{P}\, S_i$, preserves the correlation
$\rho$ at the channel output. The two signals then add coherently, as in beamforming, with
received power $2P(1 + \rho)$. Separate Berger–Tung source coding followed by MAC channel
coding destroys this gain. Lapidoth and Tinguely (2010) showed that uncoded transmission is
exactly optimal at low SNR. Above the threshold the optimal scheme, and the minimum
distortion, are unknown.

This entry is the lossy, quadratic-Gaussian counterpart of the lossless discrete problems in the
catalog entries `correlated-sources-over-mac` and `correlated-sources-over-bc`. Those ask when
correlated discrete sources can be recovered without loss. This one asks for the exact
mean-squared-error tradeoff for Gaussian sources.

**Related questions.**
- *Broadcast version.* One transmitter observes $(S_1^n, S_2^n)$ and sends $X^n$ under power
  $P$ over $Y_{i,t} = X_t + Z_{i,t}$, $i = 1, 2$; receiver $i$ estimates $S_i$ with MSE at most
  $D_i$. Determine the region of achievable $(D_1, D_2)$ in all SNR regimes, including the
  asymmetric and high-SNR cases.
- The asymmetric MAC (unequal powers or variances).

## What is known

- **Separation is strictly suboptimal** for both the Gaussian MAC and the Gaussian BC, in
  contrast with the point-to-point case (Goblick 1965; Lapidoth–Tinguely 2010;
  Bross–Lapidoth–Tinguely 2010).
- **Low SNR, MAC.** Uncoded transmission $X_i = \sqrt{P}\, S_i$ is exactly optimal whenever
  $P/N \le \rho/(1 - \rho^2)$, and it beats separate Berger–Tung plus MAC coding
  (Lapidoth–Tinguely 2010).
- **Above the threshold, MAC.** Hybrid digital–analog (HDA) schemes strictly outperform both
  uncoded transmission and separation (Lapidoth–Tinguely 2010; Minero–Lim–Kim 2015). A strict
  gap remains between the HDA inner bounds and cooperative or genie-aided outer bounds, for
  example at $\rho = 1/2$, $P/N = 5$ (Lapidoth–Tinguely 2010).
- **Broadcast channel.** Uncoded and HDA schemes dominate separation, and the distortion
  region is characterized up to constant factors (Bross–Lapidoth–Tinguely 2010;
  Tian–Diggavi–Shamai 2011). The exact region is open, notably in asymmetric and high-SNR
  regimes.
- **Pitfall.** Goblick's point-to-point optimality of uncoded transmission does not carry over
  to networks. The uncoded MAC scheme is optimal only because it exploits the source
  correlation coherently, and only below the SNR threshold.

## References

- A. Lapidoth and S. Tinguely, "Sending a bivariate Gaussian over a Gaussian MAC," IEEE Trans.
  Inf. Theory, 2010.
- S. I. Bross, A. Lapidoth, and S. Tinguely, "Broadcasting correlated Gaussians," IEEE Trans.
  Inf. Theory, 2010.
- C. Tian, S. Diggavi, and S. Shamai (Shitz), "Approximate characterizations for the Gaussian
  source broadcast distortion region," IEEE Trans. Inf. Theory, 2011.
- P. Minero, S. H. Lim, and Y.-H. Kim, "A unified approach to hybrid coding," IEEE Trans. Inf.
  Theory, 2015.
- T. J. Goblick, "Theoretical limitations on the transmission of data from analog sources,"
  IEEE Trans. Inf. Theory, 1965.
