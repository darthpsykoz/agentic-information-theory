---
id: mismatched-decoding-capacity
title: Single-Letter Characterization of the Mismatched Decoding Capacity
summary: A receiver often decodes with a fixed scoring rule that is not matched to the true channel. What is the highest reliable rate under such a mismatched decoder? Known formulas give lower and upper bounds that do not meet, even for channels with three inputs.
status: attempted
category: channel-capacity
posed_by: Imre Csiszár and János Körner; J. Y. N. Hui; Imre Csiszár and Prakash Narayan
posed_year: 1981
tags: [channel-capacity, mismatched-decoding, decoding-metric, lm-rate, single-letter]
lean_status: pending
---

## Statement

Let $W(y \mid x)$ be a discrete memoryless channel (DMC) with finite input and output alphabets
$\mathcal{X}, \mathcal{Y}$, and fix a nonnegative **decoding metric**
$q : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}_{\ge 0}$. For a codebook
$\{x^n(1), \dots, x^n(M)\} \subseteq \mathcal{X}^n$ and a received word $y^n$, the
**maximum-metric decoder** outputs
$$\hat m = \arg\max_{m} \prod_{i=1}^n q\bigl(x_i(m), y_i\bigr),$$
with ties counted as errors (pessimistic tie-breaking). The **mismatch capacity** $C_q(W)$ is the
supremum of rates $R$ for which there are codebooks with $M \ge 2^{nR}$ whose error probability
under this decoder tends to $0$ as $n \to \infty$. (For a maximum-metric decoder, removing
codewords never creates new errors, so average and maximal error give the same $C_q(W)$.)

For an input distribution $P_X$, let $P = P_X \times W$ and assume first that $q > 0$. The
**LM rate** (Csiszár–Körner 1981; Hui 1983) is
$$R_{\mathrm{LM}}(W, q) = \max_{P_X}\ \min_{\tilde P_{XY}}\ I_{\tilde P}(X; Y),$$
where the minimum is over joint distributions $\tilde P_{XY}$ with $\tilde P_X = P_X$,
$\tilde P_Y = P_Y$ and $\mathbb{E}_{\tilde P}[\log q(X,Y)] \ge \mathbb{E}_{P}[\log q(X,Y)]$.
Its $k$-letter version $R^{(k)}_{\mathrm{LM}} = \frac1k R_{\mathrm{LM}}(W^{\otimes k}, q^{\otimes k})$
applies the same formula to the product channel on $\mathcal{X}^k$ with the product metric.

**Problem.** Determine $C_q(W)$ for every finite pair $(W, q)$. An answer is a single-letter
(or otherwise computable) formula for $C_q(W)$ valid for all finite DMCs and metrics, or a proof
that no formula of a stated computable form exists.

**Concrete formal target (multi-letter LM tightness).** Prove or disprove: for every finite DMC
$W$ and every metric $q > 0$,
$$C_q(W) = \lim_{k \to \infty} R^{(k)}_{\mathrm{LM}}(W, q).$$

## Background

Mismatched decoding models a receiver that is constrained to use a fixed decoding rule, for
instance because the channel law is only partly known or because the optimal metric is too costly
to evaluate. Maximum-likelihood decoding is the special case $q = W$, where $C_q(W)$ is the Shannon
capacity. For general $q$ the problem has resisted a single-letter solution for more than four
decades, and it contains hard combinatorial problems as special cases: Csiszár and Narayan (1995)
noted that zero-error capacity (and hence Shannon capacities of graphs, $\log \Theta(G)$) arises
as a mismatch capacity with a $\{0,1\}$-valued metric. A general computable formula for $C_q(W)$
would therefore in particular compute zero-error capacities.

The known achievable rates come from random-coding ensembles (i.i.d., constant-composition,
superposition and multi-letter) and the known converses from auxiliary-channel arguments. The two
sides do not meet in general. See also the catalog entry `undetected-error-exponent-dmc`, which
records related mismatched and erasure decoding exponents.

**Related questions.** (i) Close the gap for ternary-input channels ($|\mathcal{X}| = 3$), where
no matching bounds are known. (ii) Determine $C_q(W)$ for binary-input DMCs, where the LM rate is
known not to be tight in general (see below). (iii) Decide whether superposition or other
multi-user ensembles achieve $C_q(W)$.

## What is known

- **Achievability.** The generalized mutual information (GMI) rate, achieved by i.i.d. random
  coding, is a lower bound (Kaplan–Shamai 1993). Constant-composition random coding achieves the
  larger LM rate $R_{\mathrm{LM}}$ (Csiszár–Körner 1981; Hui 1983).
- **Single-letter LM rate is not tight in general.** Lapidoth (1996) showed via parallel/product
  channels and multiple-access arguments that multi-letter rates $R^{(k)}_{\mathrm{LM}}$ and
  superposition-type coding can strictly beat $R^{(1)}_{\mathrm{LM}}$.
- **Binary-input channels.** Balakirsky (1995) claimed $C_q(W) = R_{\mathrm{LM}}(W, q)$ for every
  binary-input DMC. Scarlett, Somekh-Baruch, Martinez and Guillén i Fàbregas (2015) gave a
  binary-input DMC on which a superposition-coding rate strictly exceeds the LM rate, so this
  converse is false as stated. Binary-input, binary-output channels are settled: there the
  mismatch capacity is either $C(W)$ or $0$ (as recovered by Asadi Kangarshahi–Guillén i Fàbregas 2021).
- **Multi-letter characterization.** Csiszár and Narayan (1995) set up the general framework,
  including the multi-letter LM rates and the erasures-only special case. A general (non-computable)
  multi-letter formula for the mismatch capacity is given by Somekh-Baruch (2015). Whether the
  limit of $R^{(k)}_{\mathrm{LM}}$ equals $C_q(W)$ is open.
- **Single-letter upper bounds.** Asadi Kangarshahi and Guillén i Fàbregas (2021) gave the first
  nontrivial general single-letter upper bound, the mutual information of a transformed channel
  on which a maximum-likelihood error implies a mismatched error in the original channel. It is
  computed by a convex-concave program, holds as a strong converse, can be strictly below $C(W)$,
  matches $C_q(W)$ in some non-binary cases, and its multi-letter version does not improve on it.
  Somekh-Baruch (2022) gave a different single-letter upper bound via multicast transmission over
  auxiliary channels, which improves on it.
- **Open gap.** No matching upper and lower bounds are known for general $(W, q)$, even for
  ternary-input channels.
- **Pitfalls.** Tie-breaking matters when $q$ takes the value $0$: optimistic and pessimistic tie
  rules can give different capacities, and $\log q$ in the LM formula needs a convention. Assuming
  that single-letter i.i.d. or constant-composition ensembles are optimal fails on product
  channels, where superposition or multi-user coding strictly improves on $R_{\mathrm{LM}}$
  (Lapidoth 1996).
- Survey: Scarlett, Guillén i Fàbregas, Somekh-Baruch and Martinez (2020).

## References

- I. Csiszár and J. Körner, "Graph decomposition: A new key to coding theorems," IEEE Trans. Inf.
  Theory, 1981.
- J. Y. N. Hui, "Fundamental issues of multiple accessing," Ph.D. dissertation, MIT, 1983.
- G. Kaplan and S. Shamai (Shitz), "Information rates and error exponents of compound channels
  with application to antipodal signaling in a fading environment," AEÜ, 1993.
- V. B. Balakirsky, "A converse coding theorem for mismatched decoding at the output of
  binary-input memoryless channels," IEEE Trans. Inf. Theory, 1995.
- I. Csiszár and P. Narayan, "Channel capacity for a given decoding metric," IEEE Trans. Inf.
  Theory, 1995.
- A. Lapidoth, "Mismatched decoding and the multiple-access channel," IEEE Trans. Inf. Theory,
  1996.
- A. Somekh-Baruch, "A general formula for the mismatch capacity," IEEE Trans. Inf. Theory,
  2015.
- J. Scarlett, A. Somekh-Baruch, A. Martinez, and A. Guillén i Fàbregas, "A counter-example to the
  mismatched decoding converse for binary-input discrete memoryless channels," IEEE Trans. Inf.
  Theory, vol. 61, no. 10, pp. 5387–5395, 2015. arXiv:1508.02374.
- J. Scarlett, A. Guillén i Fàbregas, A. Somekh-Baruch, and A. Martinez, "Information-theoretic
  foundations of mismatched decoding," Found. Trends Commun. Inf. Theory, 2020.
- E. Asadi Kangarshahi and A. Guillén i Fàbregas, "A single-letter upper bound to the mismatch
  capacity," IEEE Trans. Inf. Theory, vol. 67, no. 4, pp. 2013–2033, 2021. arXiv:2004.01785.
- A. Somekh-Baruch, "A single-letter upper bound on the mismatch capacity via multicast
  transmission," 2022.
