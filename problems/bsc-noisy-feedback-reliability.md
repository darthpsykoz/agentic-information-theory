---
id: bsc-noisy-feedback-reliability
title: Error Exponent of the BSC with Noisy Feedback and the Threshold for Strict Gain
summary: Perfect feedback does not raise the capacity of a binary symmetric channel but does make errors rarer. When the feedback link is itself a noisy binary channel, how much does it still help, and how noisy can it be before the gain disappears? Only sufficient conditions are known.
status: attempted
category: channel-capacity
posed_by: Marat V. Burnashev and Hirosuke Yamamoto
posed_year: 2008
tags: [channel-capacity, error-exponent, reliability-function, feedback, noisy-feedback, binary-symmetric-channel]
lean_status: pending
---

## Statement

Fix $p \in (0, 1/2)$. A transmitter sends a message $M$, uniform on $\{1, \dots, \lceil 2^{nR} \rceil\}$, over $n$ uses of a forward $\mathrm{BSC}(p)$, with outputs $Y_1, \dots, Y_n$. With **passive noisy feedback**, after each use the transmitter observes $\tilde{Y}_i = Y_i \oplus V_i$, where $V_i$ are i.i.d. $\mathrm{Bern}(q)$ for some $q \in [0, 1/2)$, independent of everything else (the receiver's outputs are echoed through a reverse $\mathrm{BSC}(q)$). The encoder is $X_i = f_i(M, \tilde{Y}_1, \dots, \tilde{Y}_{i-1})$, and the decoder outputs $\hat{M} = g(Y_1, \dots, Y_n)$. Let $P_{e,\min}(n, R, p, q)$ be the minimum average error probability over such fixed-length codes, and define
$$E_{\mathrm{nfb}}(R, p, q) = \lim_{n \to \infty} -\frac{1}{n} \log_2 P_{e,\min}(n, R, p, q),$$
with $\liminf$ and $\limsup$ versions where the limit is not known to exist. The capacity is $C = 1 - h(p)$ for every $q$. Let $E(R, p)$ be the reliability function of $\mathrm{BSC}(p)$ without feedback, and define the threshold
$$q^*(R, p) = \sup\{q \in [0, 1/2) : E_{\mathrm{nfb}}(R, p, q) > E(R, p)\}.$$

**Problem.** Determine $E_{\mathrm{nfb}}(R, p, q)$ for $0 \le R < C$, $p \in (0, 1/2)$ and $q \in (0, 1/2)$, and in particular determine the threshold $q^*(R, p)$ below which noisy feedback strictly improves on the non-feedback reliability function. A first target is the exact zero-rate threshold $q^*(0^+, p)$ for some $p \in (0, 1/2)$.

## Background

For noiseless feedback ($q = 0$), feedback cannot increase the capacity of a memoryless channel, but it can improve reliability. With variable-length coding the improvement is dramatic: Burnashev (1976) determined the exponent $C_1(1 - R/C)$, with $C_1 = D(p \,\|\, 1 - p)$. With fixed-length block coding, feedback beats the non-feedback exponent at low positive rates (Berlekamp 1964; Zigangirov 1970), and the exact feedback reliability function is the catalog entry `bsc-feedback-reliability-function`.

Real feedback links are noisy. The question is whether, and how much, a noisy feedback link still helps, and how its benefit degrades as the feedback noise $q$ grows. Burnashev and Yamamoto showed that sufficiently clean noisy feedback still improves the BSC exponent, but the exact exponent and the exact noise threshold at which the gain disappears are unknown.

**Related questions.** (i) The same problem with **active** feedback, where the receiver may send arbitrary coded feedback bits over the reverse $\mathrm{BSC}(q)$. (ii) The variable-length reliability function with noisy feedback.

## What is known

- **Noiseless feedback, variable length.** Burnashev (1976) proved $E_{\mathrm{VLF}}(R) = C_1(1 - R/C)$ with $C_1 = D(p \,\|\, 1-p)$.
- **Noiseless feedback, fixed length.** Fixed-length feedback beats the sphere-packing exponent below a positive rate (Berlekamp 1964; Zigangirov 1970); see `bsc-feedback-reliability-function`.
- **Passive noisy feedback.** Burnashev and Yamamoto (2008, 2010) studied passive noisy feedback over $\mathrm{BSC}(q)$ and proved a *sufficient condition* on small $q$ under which noisy feedback strictly improves on the non-feedback zero-rate and low-rate error exponents.
- **Noisy variable-length feedback.** Draper and Sahai (2006) and Kim, Lapidoth and Weissman (2007) proved bounds for noisy variable-length feedback over the BSC and the AWGN channel. For the AWGN channel, noisy passive feedback destroys the doubly exponential Schalkwijk–Kailath decay for any nonzero feedback noise.
- **Open gap.** For fixed-length passive and active noisy feedback over $\mathrm{BSC}(p) / \mathrm{BSC}(q)$, the exact curve $E_{\mathrm{nfb}}(R, p, q)$ and the exact threshold $q^*(R, p)$ are open for all $R \in [0, C)$ (curated source, 2026).
- **Pitfalls.** Passive feedback (the receiver echoes $Y_i$ through $\mathrm{BSC}(q)$) must be kept separate from active feedback (the receiver applies error-correcting coding on the reverse link). Active feedback can achieve much higher exponents even when $q$ is sizable (curated source).

## References

- M. V. Burnashev and H. Yamamoto, "On zero-rate error exponent for BSC with noisy feedback," *Probl. Inf. Transm.*, 2008.
- M. V. Burnashev and H. Yamamoto, "Noisy feedback improves the BSC reliability function," in *Proc. IEEE ISIT*, 2010.
- S. C. Draper and A. Sahai, "Variable-length channel coding with noisy feedback," *Eur. Trans. Telecommun.*, 2006.
- Y.-H. Kim, A. Lapidoth, and T. Weissman, "On the reliability of Gaussian channels with noisy feedback," in *Proc. IEEE ISIT*, 2007.
