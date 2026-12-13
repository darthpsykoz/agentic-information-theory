---
id: jscc-dispersion-network-degenerate
title: Second-Order Dispersion of Joint Source–Channel Coding in Network and Degenerate Regimes
summary: For sending a source over a noisy channel at finite blocklength, the best number of source symbols per block is known to second order only in the plain point-to-point case. What is the second-order law when the decoder has side information, in multiuser settings, or when a variance term vanishes?
status: attempted
category: source-coding
posed_by: Victoria Kostina and Sergio Verdú; Da Wang, Amir Ingber and Yuval Kochman
posed_year: 2011
tags: [source-coding, joint-source-channel-coding, finite-blocklength, dispersion, side-information, network-information-theory]
lean_status: pending
---

## Statement

Let $P_{ST}$ be a joint distribution on finite alphabets $\mathcal{S} \times \mathcal{T}$, and let
$(S_i, T_i)_{i \ge 1}$ be i.i.d. $\sim P_{ST}$. Let $W : \mathcal{X} \to \mathcal{Y}$ be a discrete
memoryless channel (DMC) with capacity $C > 0$ and dispersion $V(W)$ (Polyanskiy–Poor–Verdú).
A $(k, n, \varepsilon)$ **joint source–channel code with decoder side information** is a pair
$(f, g)$ with encoder $f : \mathcal{S}^k \to \mathcal{X}^n$ and decoder
$g : \mathcal{Y}^n \times \mathcal{T}^k \to \mathcal{S}^k$ such that
$$\Pr\big[g(Y^n, T^k) \ne S^k\big] \le \varepsilon,$$
where $Y^n$ is the output of $n$ uses of $W$ with input $f(S^k)$, and the encoder does not see $T^k$.
Let $k^*(n, \varepsilon)$ be the largest $k$ for which a $(k, n, \varepsilon)$ code exists.

Write $H = H(S \mid T)$ and $\mathcal{V} = \mathrm{Var}[\log P_{S \mid T}(S \mid T)]$ (the conditional
varentropy).

**Problem.** For fixed $\varepsilon \in (0, 1)$, determine the asymptotic expansion of
$k^*(n, \varepsilon)$ as $n \to \infty$ up to $o(\sqrt{n})$, i.e. find explicit single-letter
quantities $\rho$ and $\theta(\varepsilon)$ with
$$k^*(n, \varepsilon) = \rho\, n + \theta(\varepsilon) \sqrt{n} + o(\sqrt{n}).$$
In particular, decide whether the point-to-point law of Kostina–Verdú and Wang–Ingber–Kochman
carries over with $H(S)$ and the source varentropy replaced by $H$ and $\mathcal{V}$, that is,
whether $nC - k^* H = \sqrt{n V(W) + k^* \mathcal{V}}\; Q^{-1}(\varepsilon) + o(\sqrt{n})$.

An answer is a proof of an expansion of this form, or a proof that the second-order term has a
different form (for example, one that is not Gaussian or depends on more than $V(W)$ and
$\mathcal{V}$).

## Background

Joint source–channel coding (JSCC) at finite blocklength was settled to second order for
non-degenerate point-to-point systems by Wang, Ingber and Kochman (2011) and Kostina and Verdú
(2013). Their expansion $nC - kH(S) \approx \sqrt{nV(W) + k\mathcal{V}(S)}\, Q^{-1}(\varepsilon)$
shows that joint coding strictly beats separate source and channel coding at finite blocklength,
because $\sqrt{nV + k\mathcal{V}} < \sqrt{nV} + \sqrt{k\mathcal{V}}$: a joint code pools the source
and channel fluctuations, while a separated code must budget for each. The natural next step is to
the simplest network settings, where the curated list reports that no exact second-order formula
is known.

The Statement takes the simplest network setting, lossless coding of a source with side
information at the decoder over a noisy DMC, whose first-order limit is classical (source–channel
separation holds there). It does not ask for the first-order transmissibility condition of
correlated sources over a multiple-access channel, which is itself open; see the catalog entry
`correlated-sources-over-mac`. The finite-blocklength behaviour of lossy coding with decoder side
information, even without a channel, is the subject of the catalog entry
`non-asymptotic-lossy-dispersion`.

**Related questions.**
- *Multiuser JSCC dispersion.* Exact second-order terms for lossless Slepian–Wolf correlated
  sources $(S_1, S_2)$ over a DM-MAC or Gaussian MAC, or for a Wyner–Ziv (lossy) source over a noisy
  DMC. The curated list's benchmark: two correlated binary sources over the noiseless binary adder
  MAC, or Gaussian sources over a Gaussian MAC.
- *Degenerate point-to-point JSCC.* The exact expansion when the source varentropy
  $\mathcal{V}(S) = 0$ or the channel dispersion $V(W) = 0$, and for variable-length JSCC with
  feedback.
- *Third-order terms.* For point-to-point lossy JSCC with a source not matched to the channel
  (e.g. a binary symmetric source over an AWGN channel), the exact $\log n$ term.

## What is known

- **Point-to-point, non-degenerate.** For lossless and lossy JSCC of a memoryless source over a
  memoryless channel with a unique capacity-achieving input distribution, $nC - kH(S) \approx \sqrt{nV(W) + k\mathcal{V}(S)}\, Q^{-1}(\varepsilon)$
  (with $R(D)$ and the rate-dispersion function in the lossy case) (Wang–Ingber–Kochman 2011;
  Kostina–Verdú 2013, Thm. 10; note that the Kostina–Verdú Thm. 10 formula requires a unique capacity-achieving input).
- **Separation is strictly suboptimal at finite blocklength,** even for point-to-point memoryless
  systems, because joint coding pools source and channel variance (Kostina–Verdú 2013).
- **Random-coding bounds** for JSCC (Campo–Vazquez-Vilar–Guillén i Fàbregas 2015).
- **Network settings.** For correlated sources over a MAC or a degraded broadcast channel at
  finite blocklength, only non-matching inner and outer approximations exist
  (Chen–Kostina–Effros 2019; Campo–Vazquez-Vilar–Guillén i Fàbregas), per the curated list.
- **Pitfalls.** Do not re-prove the solved point-to-point non-degenerate dispersion
  (Kostina–Verdú 2013). Separate source–channel coding is strictly suboptimal at finite blocklength
  even point to point, so a separation-based achievability cannot be expected to give the exact
  second-order term.

## References

- V. Kostina and S. Verdú, "Lossy joint source-channel coding in the finite blocklength regime,"
  IEEE Trans. Inf. Theory, 2013.
- D. Wang, A. Ingber, and Y. Kochman, "The dispersion of joint source-channel coding," Allerton
  Conf., 2011.
- A. Tauste Campo, G. Vazquez-Vilar, and A. Guillén i Fàbregas, "Random coding bounds for joint
  source-channel coding," IEEE Trans. Inf. Theory, 2015.
