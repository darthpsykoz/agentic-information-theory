---
id: z-channel-reliability-function
title: Exact Reliability Function of the Binary Z-Channel Below the Critical Rate
summary: The Z-channel sends 0 perfectly but turns 1 into 0 with probability p; it is the basic asymmetric channel. How fast can the error probability of its best codes fall with block length at rates below the critical rate? Known lower and upper bounds disagree there for every p.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon, Robert G. Gallager, and Elwyn R. Berlekamp
posed_year: 1967
tags: [channel-capacity, error-exponent, reliability-function, z-channel, asymmetric-channels, expurgated-bound]
lean_status: pending
---

## Statement

For $p \in (0, 1)$ the **binary Z-channel** $W_Z(p) : \{0, 1\} \to \{0, 1\}$ has transition probabilities
$$W_Z(0 \mid 0) = 1, \qquad W_Z(0 \mid 1) = p, \qquad W_Z(1 \mid 1) = 1 - p.$$
Its capacity is $C_Z(p) = \log_2\bigl(1 + (1-p)\, p^{p/(1-p)}\bigr)$ bits, achieved by a non-uniform input distribution with $P_X^*(1) \in (1/e, 1/2)$. For $R \in (0, C_Z(p))$ let $P_{e,\min}(n, R)$ be the minimum average block error probability of a code of length $n$ with $\lceil 2^{nR} \rceil$ codewords, and let
$$E_Z(R, p) = \lim_{n \to \infty} -\frac{1}{n} \log_2 P_{e,\min}(n, R)$$
be the reliability function (where the limit is not known to exist, an answer should give the $\liminf$ and $\limsup$ versions). Let $R_{\mathrm{cr}}(p)$ be the critical rate of $W_Z(p)$, and let $E_r(R, p)$ and $E_{\mathrm{ex}}(R, p)$ be Gallager's random-coding and expurgated exponents with the input distribution optimized at each rate.

**Problem.** Determine $E_Z(R, p)$ exactly for every $p \in (0, 1)$ and every $R \in (0, R_{\mathrm{cr}}(p))$. In particular, prove or disprove that $E_Z(R, p) = \max\{E_r(R, p), E_{\mathrm{ex}}(R, p)\}$ on this range.

## Background

The Z-channel is the canonical asymmetric binary channel. It models optical and some memory channels in which only one symbol can be corrupted. Above the critical rate its reliability function is known exactly, as for every discrete memoryless channel (DMC). Below the critical rate the problem is the asymmetric counterpart of the binary symmetric channel problem, but with an extra twist: the optimal input composition depends on the rate.

This entry is a special case of two catalog entries. The entry `bsc-reliability-function` asks the same question for the BSC. The entry `dmc-zero-rate-error-exponent` conjectures $E = \max(E_r, E_{\mathrm{ex}})$ for every binary-input DMC; its formal statement covers only strictly positive channels, so it does not include the Z-channel, which has a zero transition probability. The present entry asks for the exact low-rate exponent of this one channel.

**Related questions.** (i) The zero-rate upper bound is governed by the minimum asymmetric distance of binary codes of rate $R$ (curated source); determine this distance–rate trade-off. (ii) Determine the optimal input composition $P_X(1)$ as a function of the rate below $R_{\mathrm{cr}}(p)$.

## What is known

- **High rates.** For $R_{\mathrm{cr}}(p) \le R < C_Z(p)$, Gallager's random-coding exponent (Gallager 1965, 1968) matches the sphere-packing bound $E_{\mathrm{SP}}(R, p)$ of Shannon, Gallager and Berlekamp (1967) exactly, using optimized constant-composition inputs (Csiszár–Körner 2011).
- **Low-rate lower bound.** For $R < R_{\mathrm{cr}}(p)$, Gallager's expurgated bound $E_{\mathrm{ex}}(R, p)$ with non-uniform composition optimization gives the best lower bound (Gallager 1968; Csiszár–Körner 2011).
- **Low-rate upper bound.** The Shannon–Gallager–Berlekamp (1967) straight-line bound connects $E_{\mathrm{SP}}$ to a zero-rate upper bound; for the Z-channel the zero-rate upper bound is determined by the minimum asymmetric distance of binary codes of rate $R$ (curated source).
- **Open gap.** For every $p \in (0, 1)$ and every $R \in (0, R_{\mathrm{cr}}(p))$, the expurgated lower bound and the straight-line / distance-based upper bound disagree (curated source, 2026).
- **Zero rate (correction).** The curated source states that even the zero-rate exponent $E_Z(0, p)$ is unknown. The Z-channel has zero-error capacity $C_0 = 0$ (the two rows overlap at output $0$), so the zero-rate theorem of Shannon, Gallager and Berlekamp (1967) applies and gives $E_Z(0^+, p) = E_{\mathrm{ex}}(0^+, p)$. With Bhattacharyya coefficient $\sum_y \sqrt{W_Z(y\mid 0) W_Z(y \mid 1)} = \sqrt{p}$, this evaluates to $\max_q 2q(1-q) \cdot \tfrac12 \log_2(1/p) = \tfrac14 \log_2(1/p)$ [derived here, not taken from the source]. The open range is $0 < R < R_{\mathrm{cr}}(p)$.
- **Capacity and input structure.** The capacity formula and capacity-achieving input of the Z-channel are classical; Tallini and Bose (2008) study the capacity and reliability function of the Z-channel.
- **Pitfalls.** Contrary to an earlier catalog note claiming $P_X(1)$ is never $1/2$ below $R_{\mathrm{cr}}(p)$, the uniform input distribution $P_X(1) = 1/2$ is in fact optimal for both $E_r(R, p)$ and $E_{\mathrm{ex}}(R, p)$ throughout $(0, R_{\mathrm{cr}}(p)]$; rate-dependent non-uniform optimization enters above $R_{\mathrm{cr}}(p)$ (and constant-composition bounds still outperform naive i.i.d. random coding at low rates).

## References

- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, Ch. 5.
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels," *Inform. Control*, 1967.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge Univ. Press, 2011, Ch. 10.
- L. G. Tallini and B. Bose, "On the capacity and reliability function of the Z-channel," in *Proc. IEEE ISIT*, 2008.
