---
id: compound-dmc-reliability-function
title: Exact Reliability Function of the Compound DMC (Two-State Compound Channel)
summary: A compound channel is one of several known channels, but neither sender nor receiver knows which. Its capacity has been known since 1959, but the best error exponent is not, even for two binary states whose best input distributions differ. The question is which codes and decoders achieve it.
status: attempted
category: channel-capacity
posed_by: Imre Csiszár and János Körner
posed_year: 1981
tags: [channel-capacity, error-exponent, reliability-function, compound-channel, universal-decoding]
lean_status: pending
---

## Statement

Let $\mathcal{W} = \{W_\theta : \theta \in \Theta\}$ be a **compound discrete memoryless channel**: a finite family of DMCs $W_\theta : \mathcal{X} \to \mathcal{Y}$ on common finite alphabets. A code of length $n$ with $M = \lceil 2^{nR} \rceil$ messages has a single encoder and a single decoder, neither of which knows $\theta$. Its performance is the worst-case average error probability $\max_{\theta \in \Theta} P_e(W_\theta)$. The compound capacity is
$$C(\mathcal{W}) = \max_{P_X} \min_{\theta \in \Theta} I(P_X, W_\theta).$$
For $0 \le R < C(\mathcal{W})$ let $P_{e,\min}(n, R)$ be the minimum worst-case error probability, and define the **compound reliability function**
$$E_{\mathrm{comp}}(R, \mathcal{W}) = \lim_{n \to \infty} -\frac{1}{n} \log_2 P_{e,\min}(n, R),$$
with $\liminf$ and $\limsup$ versions where the limit is not known to exist. Write $E_r(R, P_X, W)$ and $E_{\mathrm{SP}}(R, P_X, W)$ for the fixed-composition random-coding and sphere-packing exponents.

**Problem.** Determine $E_{\mathrm{comp}}(R, \mathcal{W})$ for all $0 \le R < C(\mathcal{W})$. The canonical concrete case is $|\Theta| = 2$ with two binary channels whose capacity-achieving input distributions differ (for example $\mathrm{BSC}(p)$ together with a Z-channel, or two general $2 \times 2$ DMCs). For such a pair, determine on which rates $E_{\mathrm{comp}}(R, \mathcal{W}) = \max_{P_X} \min_\theta E_{\mathrm{SP}}(R, P_X, W_\theta)$, and determine $E_{\mathrm{comp}}$ at the remaining rates.

## Background

Blackwell, Breiman and Thomasian (1959) determined the capacity of the compound channel. The natural next question is its error exponent. Csiszár and Körner (1981) showed that the universal maximum mutual information (MMI) decoder achieves the worst-case random-coding exponent without knowing the state, which gives the exponent exactly on a high-rate region. Below that region, and whenever different states prefer different input compositions, the minimax and maximin forms of the bounds and the universal expurgated bounds separate. The problem is a basic test of universal coding: how much reliability must be paid for not knowing the channel.

Related catalog entries: `bsc-reliability-function` (the single-state BSC case below the critical rate) and `avc-deterministic-maximal-error` (the arbitrarily varying channel, where the state may change from symbol to symbol).

**Related questions.** (i) For a two-state compound DMC with distinct capacity-achieving inputs, does the exact high-rate reliability function require random or mixed compositions, or do single constant-composition codes suffice? (ii) Characterize the exact universal low-rate expurgated exponent below the critical rate.

## What is known

- **Capacity.** $C(\mathcal{W}) = \max_{P_X} \inf_\theta I(P_X, W_\theta)$ (Blackwell–Breiman–Thomasian 1959).
- **High rates.** Above the critical rate, the universal MMI decoder achieves the worst-case random-coding exponent $\max_{P_X} \inf_\theta E_r(R, P_X, W_\theta)$, which matches the compound sphere-packing bound $\max_{P_X} \inf_\theta E_{\mathrm{SP}}(R, P_X, W_\theta)$ on the high-rate region where all active states share the same optimal input type (Csiszár–Körner 1981).
- **Where the bounds diverge.** When different states prefer different input compositions, or below the critical rate, the minimax and maximin forms and the universal expurgated bounds diverge (Csiszár–Körner 1981; Merhav 2013).
- **Channel uncertainty survey.** Lapidoth and Narayan (1998) survey compound and arbitrarily varying channels and universal decoding.
- **Open gap.** For a general finite-state compound DMC, even with $|\Theta| = 2$ and distinct capacity-achieving inputs, the questions above remain open (curated source, 2026).
- **Pitfalls.** Universal MMI decoding does not automatically match ML expurgation below the critical rate. The standard compound channel, where neither encoder nor decoder knows $\theta$, must be distinguished from the compound channel with receiver CSI, where the decoder knows $\theta$ (curated source).

## References

- D. Blackwell, L. Breiman, and A. J. Thomasian, "The capacity of a class of channels," *Ann. Math. Statist.*, 1959.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge Univ. Press, 2011, Ch. 10 and 12.
- A. Lapidoth and P. Narayan, "Reliable communication under channel uncertainty," *IEEE Trans. Inf. Theory*, 1998.
- N. Merhav, "Universal decoding for arbitrary channels relative to a given class of decoding metrics," *IEEE Trans. Inf. Theory*, 2013.
