---
id: wyner-ziv-excess-distortion-exponent
title: Excess-Distortion Exponent of Wyner–Ziv Lossy Source Coding
summary: In Wyner–Ziv coding a source is compressed for a decoder that already holds correlated side information. How fast can the probability that the distortion exceeds its target fall with block length? Without side information Marton solved this in 1974; with side information the bounds still disagree, even for binary sources.
status: attempted
category: source-coding
posed_by: Benjamin G. Kelly and Aaron B. Wagner
posed_year: 2012
tags: [source-coding, wyner-ziv, side-information, error-exponent, excess-distortion, rate-distortion]
lean_status: pending
---

## Statement

Let $(X_i, Y_i)_{i \ge 1}$ be i.i.d. with joint distribution $P_{XY}$ on finite alphabets $\mathcal{X} \times \mathcal{Y}$, and let $d : \mathcal{X} \times \hat{\mathcal{X}} \to [0, \infty)$ be a distortion measure. A Wyner–Ziv code of length $n$ and rate $R$ consists of an encoder $f : \mathcal{X}^n \to \{1, \dots, \lfloor 2^{nR} \rfloor\}$, which observes only $X^n$, and a decoder $g : \{1, \dots, \lfloor 2^{nR} \rfloor\} \times \mathcal{Y}^n \to \hat{\mathcal{X}}^n$, which also observes the side information $Y^n$. Its **excess-distortion probability** is
$$P_e(f, g; D) = \Pr\Bigl[\frac{1}{n} \sum_{i=1}^n d(X_i, \hat{X}_i) > D\Bigr], \qquad \hat{X}^n = g(f(X^n), Y^n).$$
Let $P_{e,\min}(n, R, D)$ be the minimum over all such codes, and let $R_{\mathrm{WZ}}(D)$ be the Wyner–Ziv rate-distortion function of $(P_{XY}, d)$. For $R > R_{\mathrm{WZ}}(D)$ define the optimal excess-distortion exponent
$$E_{\mathrm{WZ}}(R, D) = \lim_{n \to \infty} -\frac{1}{n} \log_2 P_{e,\min}(n, R, D),$$
with $\liminf$ and $\limsup$ versions where the limit is not known to exist. Write $R_{\mathrm{WZ}}(Q_{XY}, D)$ for the Wyner–Ziv function of a joint distribution $Q_{XY}$, and
$$E_{\mathrm{out}}(R, D) = \inf_{Q_{XY} :\, R_{\mathrm{WZ}}(Q_{XY}, D) > R} D(Q_{XY} \,\|\, P_{XY})$$
for the Marton-type outer bound of Kelly and Wagner (2012).

**Problem.** Give a single-letter characterization of $E_{\mathrm{WZ}}(R, D)$ that matches between achievability and converse. The canonical test case is the doubly symmetric binary source ($X \sim \mathrm{Bern}(1/2)$, $X \oplus Y \sim \mathrm{Bern}(p)$ independent of $X$) under Hamming distortion with $D \in (0, p)$. For it, determine $E_{\mathrm{WZ}}(R, D)$ for $R > R_{\mathrm{WZ}}(D)$, and in particular decide whether $E_{\mathrm{WZ}}(R, D) = E_{\mathrm{out}}(R, D)$.

## Background

For lossy source coding without side information, Marton (1974) determined the excess-distortion exponent exactly: an atypical source type $Q_X$ causes an error only if its rate-distortion function exceeds $R$, and the encoder can adapt to the observed type. With side information at the decoder, the encoder sees only the type of $X^n$, not the joint type of $(X^n, Y^n)$, so it cannot adapt its binning rate to atypical side-information realizations. This is the source of the gap between the achievable random-binning exponent and the change-of-measure outer bound.

The lossless special case $D = 0$ is the Slepian–Wolf exponent with side information at the decoder, itself open below a critical rate (catalog entry `slepian-wolf-error-exponent`). The second-order (dispersion) counterpart of lossy coding is the catalog entry `non-asymptotic-lossy-dispersion`.

**Related questions.** (i) Determine $E_{\mathrm{WZ}}(R, D)$ for general $(P_{XY}, d)$. (ii) Determine the corresponding exponents for variable-rate Wyner–Ziv coding, which behave differently from fixed-rate coding (Weinberger–Merhav 2017).

## What is known

- **No side information.** Marton (1974) proved $E_s(R, D) = \inf_{Q_X :\, R(Q_X, D) > R} D(Q_X \,\|\, P_X)$, continuous in $R$ under mild conditions.
- **Wyner–Ziv bounds.** Kelly and Wagner (2012) established an achievable random-binning / type-covering lower bound and the Marton-type outer bound $E_{\mathrm{out}}(R, D)$, and proved tightness only in restricted regimes, for example the lossless case $D = 0$ (Slepian–Wolf) at high rates above the critical rate, or degraded / high-rate corners.
- **Open gap.** For general $(P_{XY}, d)$, even the doubly symmetric binary source under Hamming distortion with $D \in (0, p)$, the Kelly–Wagner random-binning lower bound strictly trails the Marton-type outer bound across low-to-moderate excess rates $R - R_{\mathrm{WZ}}(D)$ (curated source, 2026). Even the $D = 0$ Slepian–Wolf exponent is open below its critical rate (see `slepian-wolf-error-exponent`).
- **Variable rate.** Weinberger and Merhav (2017) determined the optimum trade-off between the error exponent and the excess-rate exponent for variable-rate Slepian–Wolf coding; variable-rate and fixed-rate Wyner–Ziv exponents behave differently.
- **Pitfalls.** Unlike the point-to-point Marton setting, the encoder does not know the joint empirical type $Q_{XY}$ (only $Q_X$), which prevents it from adapting its binning rate to atypical $(X^n, Y^n)$ realizations (curated source).

## References

- K. Marton, "Error exponent for source coding with a fidelity criterion," *IEEE Trans. Inf. Theory*, 1974.
- B. G. Kelly and A. B. Wagner, "Reliability in source coding with side information," *IEEE Trans. Inf. Theory*, 2012.
- N. Weinberger and N. Merhav, "Optimum tradeoff between the error exponent and the excess-rate exponent of variable-rate Slepian–Wolf coding," *IEEE Trans. Inf. Theory*, 2017.
