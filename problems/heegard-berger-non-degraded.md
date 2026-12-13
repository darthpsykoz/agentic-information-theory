---
id: heegard-berger-non-degraded
title: Heegard–Berger Rate-Distortion Function with Non-Degraded Side Information
summary: One encoder compresses a source for two decoders that hold different, non-nested side information, each wanting its own reconstruction quality. The minimum rate is known when one decoder's side information is a degraded version of the other's, but not in general, even for simple binary examples.
status: attempted
category: source-coding
posed_by: Chris Heegard and Toby Berger
posed_year: 1985
tags: [source-coding, rate-distortion, side-information, heegard-berger, wyner-ziv, single-letter-characterization]
lean_status: pending
---

## Statement

Let $(X, Y_1, Y_2) \sim P_{X Y_1 Y_2}$ be a discrete memoryless source on finite alphabets, and
let $d_k : \mathcal{X} \times \hat{\mathcal{X}}_k \to [0, \infty)$, $k = 1, 2$, be distortion
measures. An encoder observes $X^n$ and sends one message $M \in \{1, \dots, 2^{nR}\}$ to two
decoders. Decoder $k$ observes $(M, Y_k^n)$ and outputs $\hat{X}_k^n$. The pair $(D_1, D_2)$ is
achievable at rate $R$ if codes exist with
$\limsup_{n} \mathbb{E}\bigl[\frac{1}{n} \sum_{t=1}^n d_k(X_t, \hat{X}_{k,t})\bigr] \le D_k$
for $k = 1, 2$. Let $R(D_1, D_2)$ be the infimum of such rates. No Markov (degradedness)
relation between $Y_1$ and $Y_2$ is assumed.

The **Heegard–Berger inner bound** is
$$R_{\mathrm{HB}}(D_1, D_2) = \min \Bigl[\max\{I(X; U \mid Y_1),\, I(X; U \mid Y_2)\} + I(X; V_1 \mid U, Y_1) + I(X; V_2 \mid U, Y_2)\Bigr],$$
the minimum over finite-alphabet auxiliaries $(U, V_1, V_2)$ with
$(U, V_1, V_2) - X - (Y_1, Y_2)$ and functions $g_k$ with
$\mathbb{E}[d_k(X, g_k(U, V_k, Y_k))] \le D_k$. Always $R(D_1, D_2) \le R_{\mathrm{HB}}(D_1, D_2)$.

**Problem.** Give a single-letter characterization of $R(D_1, D_2)$ for general non-degraded
side information with two decoders. The concrete test case: let $X \sim \mathrm{Bern}(1/2)$,
let $Y_1$ be the output of a binary symmetric channel $\mathrm{BSC}(p)$ with input $X$, and let
$Y_2$ be the output of a binary erasure channel $\mathrm{BEC}(\varepsilon)$ with input $X$, with
Hamming distortion at both decoders. Determine $R(D_1, D_2)$ for this source, and in particular
prove or disprove $R(D_1, D_2) = R_{\mathrm{HB}}(D_1, D_2)$ for all $(p, \varepsilon, D_1, D_2)$
for which neither side information is degraded with respect to the other.

## Background

Heegard and Berger (1985) introduced the problem of rate distortion when side information may
be absent or may differ between decoders. It is the basic model of lossy broadcasting of one
source to receivers with different side information. It reduces to the Wyner–Ziv problem with
one decoder. With degraded side information the optimal scheme is a layered Wyner–Ziv code,
and the problem is solved. Without degradedness, a single description must serve Wyner–Ziv
test channels that conflict across decoders, and no matching converse is known.

The problem is the special case $X_1 = X_2 = X$, $R_1 = R_2 = 0$ of the lossy Gray–Wyner network
with decoder side information (see the catalog entry `gray-wyner-lossy`, whose Statement asks
whether a split-binning inner bound is tight for every such network). This entry isolates the
single-rate Heegard–Berger function and a specific binary instance.

**Related questions.**
- $K \ge 3$ decoders with non-degraded side information $Y_1, \dots, Y_K$: even the structure of
  optimal auxiliary random variables is unknown.

## What is known

- **Degraded side information.** If $X - Y_1 - Y_2 - \dots - Y_K$ (physically or stochastically
  degraded), the rate-distortion function is known in single-letter form (Heegard–Berger 1985;
  Kaspi 1994).
- **General inner bound.** For two decoders, $R_{\mathrm{HB}}$ above, with three auxiliaries,
  is achievable (Heegard–Berger 1985).
- **Lossless case.** For $D_1 = D_2 = 0$ (Hamming), $R = \max_k H(X \mid Y_k)$ (Sgarro 1977).
- **Special cases and $K \ge 3$.** Timo, Chan and Grant (2011) solved specific binary-erasure
  and complementary side-information cases and gave tightened bounds for $K \ge 3$.
- **Product sources.** Watanabe (2013) characterized the rate-distortion function for a product
  of two sources with side information at the decoders.
- **Open instance.** For non-degraded two-decoder side information, even for the binary
  $\mathrm{BSC}(p)$ / $\mathrm{BEC}(\varepsilon)$ example above with Hamming distortion, the
  Heegard–Berger (1985) inner bound is not known to match any outer bound.
- **Pitfall.** Sgarro's lossless formula $\max_k H(X \mid Y_k)$ does not extend to the lossy
  case: in general one cannot achieve $\max_k R_{\mathrm{WZ},k}(D_k)$, the largest of the
  individual Wyner–Ziv rates, because the Wyner–Ziv test channels conflict across decoders.

## References

- C. Heegard and T. Berger, "Rate distortion when side information may be absent," IEEE Trans.
  Inf. Theory, 1985.
- A. H. Kaspi, "The rate-distortion function when side-information may be present at the
  decoder," IEEE Trans. Inf. Theory, 1994.
- A. Sgarro, "Source coding with side information at several decoders," IEEE Trans. Inf.
  Theory, 1977.
- R. Timo, T. Chan, and A. Grant, "Rate distortion with side-information at many decoders,"
  IEEE Trans. Inf. Theory, 2011.
- S. Watanabe, "The rate-distortion function for product of two sources with side-information
  at decoders," IEEE Trans. Inf. Theory, 2013.
