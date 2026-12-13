---
id: gaussian-distributed-hypothesis-testing
title: Type-II Error Exponent of Gaussian Distributed Hypothesis Testing Beyond Independence
summary: One terminal compresses its Gaussian observations at a limited rate for another that must decide which of two correlations generated the data. When the alternative is independence the best error exponent is known. For two nonzero correlations it is not known whether Gaussian quantization and binning is optimal.
status: attempted
category: statistical-info-theory
posed_by: Rudolf Ahlswede and Imre Csiszár (general problem); Md. Saifur Rahman and Aaron B. Wagner (Gaussian case)
posed_year: 2012
tags: [hypothesis-testing, error-exponents, gaussian, multiterminal, binning, interaction]
lean_status: pending
---

## Statement

Let $(X_j, Y_j)_{j=1}^n$ be i.i.d. pairs of jointly Gaussian random variables with zero means and
unit variances, with correlation coefficient $\rho_0$ under the null hypothesis $H_0$ and $\rho_1$
under the alternative $H_1$, where $\rho_0 \ne \rho_1$ and $\rho_0, \rho_1 \in (-1, 1)$. An
encoder observes $X^n$ and sends $M = f_n(X^n) \in \{1, \dots, \lfloor 2^{nR} \rfloor\}$ at rate
$R > 0$ bits per sample to a decoder that observes $(M, Y^n)$ and decides between $H_0$ and $H_1$.
Let $\beta_n^*(R, \varepsilon)$ be the minimum type-II error probability subject to type-I error
probability at most $\varepsilon$, and define the Stein exponent
$$E^*(R; \rho_0, \rho_1) = \lim_{\varepsilon \to 0^+} \limsup_{n \to \infty} -\frac1n \ln \beta_n^*(R, \varepsilon).$$

**Problem.** Determine $E^*(R; \rho_0, \rho_1)$ for all $R > 0$ when $\rho_0 \ne 0$ and
$\rho_1 \ne 0$ (testing *not* against independence). In particular, decide whether the
Shimokawa–Han–Amari exponent with a jointly Gaussian auxiliary (Gaussian quantize-and-bin) is
optimal; the source singles out $\rho_0 = 0.8$, $\rho_1 = 0.4$, $R = 0.5$ as a test case.

## Background

Distributed hypothesis testing under communication constraints, posed by Ahlswede and Csiszár
(1986), generalizes the Chernoff–Stein lemma to multiterminal data. The catalog entry
`distributed-hypothesis-testing-exponent` asks for the exponent of general one-way testing over
*finite* alphabets. The present entry asks for the scalar Gaussian case with two nonzero
correlations, where finite-alphabet results do not apply directly and where Rahman and Wagner
(2012) settled only the case $\rho_1 = 0$.

**Related question (interactive testing; from the source).** If encoder and decoder exchange
$k \ge 2$ rounds of messages with rates $(R_1, \dots, R_k)$, characterize the exact type-II error
exponent region $E^*(R_1, \dots, R_k)$, even for discrete testing against independence
($Q_{XY} = P_X P_Y$). A single-letter converse for $k = 2$ rounds of testing against independence
is open.

## What is known

- **Discrete testing against independence:** $E^*(R) = \max_{U - X - Y:\, I(U; X) \le R} I(U; Y)$
  (Ahlswede and Csiszár 1986).
- **Conditional independence and the Gaussian case with $\rho_1 = 0$:** Rahman and Wagner (2012)
  solved one-way testing against conditional independence and the Gaussian testing-against-
  independence case, proving that a Gaussian auxiliary is optimal and
  $E^*(R; \rho_0, 0) = \frac12 \ln \frac{1}{1 - \rho_0^2 (1 - 2^{-2R})}$ (nats, with $R$ in bits).
- **General $(\rho_0, \rho_1)$ with $\rho_1 \ne 0$:** Shimokawa, Han and Amari (1994) and Rahman and
  Wagner (2012) give single-letter achievable exponents (Gaussian quantize-and-bin), while Watanabe
  (2022) and Weinberger and Kochman (2019) derived outer bounds via strong-converse and blowing-up
  methods; a strict gap remains between the achievable exponents and the best outer bounds
  (source).
- **Interactive testing:** Xiang and Kim (2013) proved a $k$-round achievable exponent and showed
  that 2-round interaction strictly beats 1-round at the same sum rate; matching converses are known
  only in special zero-rate or Markov cases (source).
- **Pitfalls:** when $\rho_1 \ne 0$ the decoder's optimal Neyman–Pearson test depends on both
  $P_{UY}$ and $Q_{UY}$, which breaks the standard single-letter data-processing reduction; proving
  Gaussian optimality of an auxiliary $U$ requires handling the non-convex relative entropy
  difference $D(P_{UY} \| Q_{UY})$ (source).

## References

- R. Ahlswede and I. Csiszár, "Hypothesis testing with communication constraints," IEEE Trans. Inf.
  Theory, 1986.
- M. S. Rahman and A. B. Wagner, "On the optimality of binning for distributed hypothesis testing,"
  IEEE Trans. Inf. Theory, 2012.
- Y. Xiang and Y.-H. Kim, "Interactive hypothesis testing against independence," IEEE ISIT, 2013.
- S. Watanabe, "Neyman–Pearson test for zero-rate multiterminal hypothesis testing," IEEE Trans.
  Inf. Theory, 2018.
- S. Watanabe, "A converse bound on the error exponent of distributed hypothesis testing," IEEE
  Trans. Inf. Theory, 2022.
