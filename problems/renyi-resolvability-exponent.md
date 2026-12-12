---
id: renyi-resolvability-exponent
title: Exact Rényi Resolvability (Soft-Covering) Exponent for Orders α > 2
summary: Sending a random codeword through a noisy channel can imitate a target output distribution, and the imitation improves exponentially with blocklength. For Rényi divergence of order above 2 the exact exponent is unknown even for random codebooks, and whether the best codebooks beat random ones is also open.
status: attempted
category: security-privacy
posed_by: Lei Yu and Vincent Y. F. Tan
posed_year: 2019
tags: [channel-resolvability, soft-covering, renyi-divergence, error-exponents, strong-secrecy, wiretap-channel]
lean_status: pending
---

## Statement

Let $W(y \mid x)$ be a discrete memoryless channel with finite alphabets $\mathcal{X}, \mathcal{Y}$,
let $P_X$ be an input distribution and $P_Y = P_X W$ the induced output distribution. A
**codebook** of rate $R$ and blocklength $n$ is a list
$\mathcal{C} = (x^n(1), \dots, x^n(M))$, $M = \lceil 2^{nR} \rceil$, of sequences in
$\mathcal{X}^n$. It induces the output distribution
$$
Q_{\mathcal{C}}(y^n) = \frac{1}{M} \sum_{m=1}^{M} W^n(y^n \mid x^n(m)).
$$
For $\alpha \in (0, \infty]$, let $D_\alpha$ be the Rényi divergence of order $\alpha$. Let
$R_\alpha^*(P_X, W)$ be the first-order Rényi resolvability threshold: the infimum of rates at
which $D_\alpha(Q_{\mathcal{C}} \| P_Y^{\otimes n}) \to 0$ is achievable. It equals
$I(X; Y)$ for $\alpha \le 1$ and can strictly exceed $I(X; Y)$ for $\alpha > 1$.

**Random-coding exponent.** Let $\mathcal{C}_n$ consist of $M$ codewords drawn i.i.d. from
$P_X^{\otimes n}$, and define
$$
E_{\mathrm{iid}}(R, \alpha) = \lim_{n \to \infty} -\frac{1}{n} \log
\mathbb{E}_{\mathcal{C}_n}\bigl[D_\alpha(Q_{\mathcal{C}_n} \,\|\, P_Y^{\otimes n})\bigr]
$$
for $R > R_\alpha^*(P_X, W)$.

**Problem.** For every DMC $W$, input distribution $P_X$, order $\alpha \in (2, \infty)$ and rate
$R > R_\alpha^*(P_X, W)$, show that the limit $E_{\mathrm{iid}}(R, \alpha)$ exists and determine
it. An answer is a computable single-letter expression in $(P_X, W, R, \alpha)$ with a proof
that it equals $E_{\mathrm{iid}}(R, \alpha)$, or a proof that no such characterization through
the Yu–Tan upper and lower bounds is possible (for example, an explicit channel on which the true
exponent lies strictly between them and is computed by other means).

## Background

Channel resolvability asks for the smallest codebook whose channel output imitates a target
i.i.d. output distribution. Han and Verdú (1993) introduced it, and it underlies strong secrecy
for wiretap channels (the eavesdropper's output looks like noise), channel synthesis and
identification. The speed at which the imitation error decays (the soft-covering exponent) is a
dual counterpart to channel-coding error exponents: random codebooks give one exponent, and
carefully chosen codebooks might do better, as expurgation does for channel coding.

Yu and Tan (2019) found the exact i.i.d. random-coding exponent for Rényi divergence of order
$\alpha \in [0, 2] \cup \{\infty\}$, but for $\alpha \in (2, \infty)$ their upper and lower bounds
do not always coincide. See also the catalog entry `channel-simulation-permutation-invariant` for
a related channel-simulation question.

**Related questions.** (i) The **best-codebook exponent**
$E_{\mathrm{res}}^*(R, \alpha) = \sup_{\{\mathcal{C}_n\}} \liminf_{n \to \infty} -\frac{1}{n} \log D_\alpha(Q_{\mathcal{C}_n} \| P_Y^{\otimes n})$
over deterministic (non-i.i.d.) codebooks, for all $\alpha \ge 1$. (ii) Do optimal deterministic
codebooks strictly beat the i.i.d. random-coding exponent for relative entropy or total
variation at rates $R$ strictly above $I(X; Y)$? (iii) The same questions for classical–quantum
channels.

## What is known

- **First order:** Han and Verdú (1993) proved that the resolvability limit equals $I(X; Y)$ for
  $\alpha \le 1$, with applications to strong secrecy for the wiretap channel (Hayashi 2006;
  Cuff 2013). Yu (2024) characterized first-order Rényi resolvability for
  $\alpha \in (2, \infty)$.
- **Exponents, total variation:** Yagli and Cuff characterized the exact i.i.d. random-coding
  exponent for total variation.
- **Exponents, Rényi divergence:** Yu and Tan (2019) derived the exact i.i.d. random-coding decay
  exponent for Rényi divergence of order $\alpha \in [0, 2] \cup \{\infty\}$, and showed that for
  $\alpha \in (2, \infty)$ their upper and lower bounds on the random-coding exponent do not always
  coincide.
- **Best codebooks:** for optimal deterministic codebooks (allowing codebook expurgation or
  shaping, as in channel coding), almost no sharp converse beats the i.i.d. exponent (source
  summary; Cuff 2016 studies soft covering with high probability over the random codebook).
- **Pitfalls.** Distinguish the ensemble-average exponent
  $\mathbb{E}_{\mathcal{C}}[D_\alpha(Q_{\mathcal{C}} \| P_Y^{\otimes n})]$ from the best-codebook
  exponent $\min_{\mathcal{C}} D_\alpha(Q_{\mathcal{C}} \| P_Y^{\otimes n})$, the analogue of
  random-coding versus expurgated exponents in channel coding. Above order 1 the first-order
  threshold $R_\alpha^*$ can exceed $I(X; Y)$, so the exponent is only meaningful above
  $R_\alpha^*$.

## References

- T. S. Han and S. Verdú, "Approximation theory of output statistics," IEEE Trans. Inf. Theory,
  1993.
- M. Hayashi, "General nonasymptotic and asymptotic formulas in channel resolvability and
  identification capacity," IEEE Trans. Inf. Theory, 2006.
- P. Cuff, "Soft covering with high probability," IEEE ISIT, 2016.
- L. Yu and V. Y. F. Tan, "Rényi resolvability and its applications to the wiretap channel,"
  IEEE Trans. Inf. Theory, 2019.
