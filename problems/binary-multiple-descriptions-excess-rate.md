---
id: binary-multiple-descriptions-excess-rate
title: Side Distortion of Binary Symmetric Multiple Descriptions with Lossless Central Decoding
summary: A fair coin-flip sequence is split into two equal-rate descriptions so that both together recover it exactly while each alone gives a lossy copy. At total rate one bit the best side error is known, but above it the optimal tradeoff is still unknown.
status: attempted
category: source-coding
posed_by: Jack Wolf, Aaron Wyner and Jacob Ziv; Zhen Zhang and Toby Berger
posed_year: 1980
tags: [source-coding, multiple-descriptions, rate-distortion, binary-source, hamming-distortion, zhang-berger]
lean_status: pending
---

## Statement

Let $X_1, X_2, \dots$ be i.i.d. $\mathrm{Bern}(1/2)$ and let $d(x, \hat x) = \mathbf 1\{x \ne \hat x\}$ be Hamming distortion. A
two-description code of length $n$ consists of encoders $f_j : \{0,1\}^n \to \{1, \dots, 2^{nR_j}\}$ ($j = 1, 2$) and
decoders $g_1, g_2, g_0$, where side decoder $j$ outputs $\hat X_j^n = g_j(f_j(X^n))$ and the central decoder outputs
$\hat X_0^n = g_0(f_1(X^n), f_2(X^n))$. A tuple $(R_1, R_2, D_0, D_1, D_2)$ is achievable if there are codes with
$\limsup_n \frac1n \sum_{t=1}^n \mathbb E[d(X_t, \hat X_{j,t})] \le D_j$ for $j = 0, 1, 2$. Let
$\mathcal R_{\mathrm{MD}}^{\mathrm{bin}}$ be the closure of the achievable tuples.

For the symmetric slice with a lossless central decoder, define
$$
D^{\mathrm{bin}}(R) = \min\{ D : (R, R, 0, D, D) \in \mathcal R_{\mathrm{MD}}^{\mathrm{bin}} \}, \qquad \tfrac12 \le R \le 1 .
$$

**Problem.** Determine $D^{\mathrm{bin}}(R)$ for every $R \in (1/2, 1)$ in closed form or as an explicit single-letter
optimization that can be evaluated. In particular, prove or disprove that the Zhang–Berger inner bound attains
$D^{\mathrm{bin}}(R)$ on this slice.

The endpoints are known: $D^{\mathrm{bin}}(1/2) = (\sqrt2 - 1)/2$ (no excess rate, see What is known) and
$D^{\mathrm{bin}}(1) = 0$.

## Background

The multiple descriptions problem was posed at the 1979 IEEE Information Theory Workshop. The binary symmetric source
with Hamming distortion and a lossless central decoder was its first test case: Wolf, Wyner and Ziv (1980) asked how well
each half of a lossless split of a fair-coin sequence can describe the sequence on its own. For the quadratic Gaussian
source, Ozarow (1980) showed that the El Gamal–Cover (1982) inner bound is tight. For the binary source, Zhang and Berger
(1987) showed that El Gamal–Cover is strictly suboptimal once the sum rate exceeds the central rate–distortion function,
by adding a common codeword $U$. The binary symmetric source is thus the simplest instance where the tightness of the
best known scheme is in doubt.

This entry narrows the catalog entry `multiple-descriptions-general`, which asks whether the Zhang–Berger bound is tight
for every finite source, to one explicit curve. The three-description Gaussian problem is `gaussian-multiple-descriptions-3`.

**Related questions.**
- Determine the full region $\mathcal R_{\mathrm{MD}}^{\mathrm{bin}}(D_1, D_2, D_0)$, including asymmetric rates and $D_0 > 0$.
- Is the Zhang–Berger inner bound tight for the binary symmetric source on the whole region?

## What is known

- **No excess rate.** When $R_1 + R_2 = 1 - h(D_0)$, the region is characterized and El Gamal–Cover is tight (Ahlswede 1985;
  Zhang–Berger 1987). In particular, at $R_1 = R_2 = 1/2$, $D_0 = 0$, the Wolf–Wyner–Ziv (1980) outer bound
  $D \ge (\sqrt2 - 1)/2 \approx 0.2071$ is attained (Zhang–Berger 1983, "Minimum breakdown degradation in binary source
  encoding"), so $D^{\mathrm{bin}}(1/2) = (\sqrt2 - 1)/2$.
- **Correction to the source list.** The curated source states that the point $R_1 = R_2 = 1/2$, $D_0 = 0$ is open, with an
  achievable side distortion of about $0.226$. That point has no excess rate, so the results in the previous bullet settle it.
  The open question is the excess-rate regime $R > 1/2$.
- **Excess rate.** El Gamal–Cover is strictly suboptimal for the binary symmetric source with Hamming distortion in the
  excess-rate regime; a common codeword $U$ helps (Zhang–Berger 1987). Venkataramani, Kramer and Goyal (2003) generalized
  the Zhang–Berger inner bound. Outer bounds are due to Wolf–Wyner–Ziv (1980), Berger–Zhang (1983) and Fu–Yeung (2002).
- **Fu–Yeung (2002).** They studied the binary symmetric source in detail; the exact region in the general excess-rate regime
  remains open (Fu–Yeung 2002; Zhang–Berger 1987).
- **Unrefereed outer bound.** An in-repo attempt on `multiple-descriptions-general` (2026-12-01) proves, at $D_0 = 0$,
  $R \ge \tfrac12 + (D^* - D)^4/(8 \ln^2 2)$ with $D^* = (\sqrt2 - 1)/2$, while Zhang–Berger behaves like $\Theta((D^* - D)^2)$
  near $D^*$. Whether the true exponent is 2 or 4 is open.
- **Pitfalls.** Unlike the Gaussian MSE case, El Gamal–Cover is provably loose for the binary Hamming case in the excess-rate
  regime (Zhang–Berger 1987). The three-channel Gaussian model of `gaussian-multiple-descriptions-3` is a different problem.

## References

- J. K. Wolf, A. D. Wyner, and J. Ziv, "Source coding for multiple descriptions," Bell Syst. Tech. J., 1980.
- L. H. Ozarow, "On a source-coding problem with two channels and three receivers," Bell Syst. Tech. J., 1980.
- A. El Gamal and T. M. Cover, "Achievable rates for multiple descriptions," IEEE Trans. Inf. Theory, 1982.
- T. Berger and Z. Zhang, "Minimum breakdown degradation in binary source encoding," IEEE Trans. Inf. Theory, 1983.
- R. Ahlswede, "The rate-distortion region for multiple descriptions without excess rate," IEEE Trans. Inf. Theory, 1985.
- Z. Zhang and T. Berger, "New results in binary multiple descriptions," IEEE Trans. Inf. Theory, 1987.
- F.-W. Fu and R. W. Yeung, "On the multiple-description problem for the binary symmetric source," IEEE Trans. Inf. Theory, 2002.
- R. Venkataramani, G. Kramer, and V. K. Goyal, "Multiple description coding with many channels," IEEE Trans. Inf. Theory, 2003.
