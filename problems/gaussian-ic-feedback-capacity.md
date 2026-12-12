---
id: gaussian-ic-feedback-capacity
title: Exact Capacity Region of the Two-User Gaussian Interference Channel with Noiseless Feedback
summary: Two transmitter–receiver pairs interfere over a Gaussian channel, and each transmitter hears back what its own receiver got. Feedback can help enormously here, and the capacity region is known to within two bits per user, but the exact region is unknown, even for the symmetric sum rate.
status: attempted
category: network-info-theory
posed_by: Gerhard Kramer; Changho Suh and David Tse
posed_year: 2002
tags: [network-information-theory, interference-channel, feedback, gaussian-channel, constant-gap]
lean_status: pending
---

## Statement

The two-user Gaussian interference channel (IC) is
$$Y_{1,i} = X_{1,i} + h_{12} X_{2,i} + Z_{1,i}, \qquad Y_{2,i} = h_{21} X_{1,i} + X_{2,i} + Z_{2,i},$$
where $\{Z_{1,i}\}$ and $\{Z_{2,i}\}$ are i.i.d. $\mathcal{N}(0,1)$ and mutually independent, the gains
$h_{12}, h_{21}$ are real constants, and transmitter $k$ satisfies the average power constraint
$\frac1n \sum_{i=1}^n \mathbb{E}[X_{k,i}^2] \le P_k$. Each transmitter has **noiseless causal output
feedback from its own receiver**: $X_{1,i} = f_{1,i}(M_1, Y_1^{i-1})$ and
$X_{2,i} = f_{2,i}(M_2, Y_2^{i-1})$, with independent uniform messages $M_1, M_2$. Receiver $k$
decodes $M_k$ from $Y_k^n$; a rate pair is achievable if the average error probability tends to $0$.
Let $\mathcal{C}_{\mathrm{IC}}^{\mathrm{FB}}(P_1, P_2, h_{12}, h_{21})$ be the closure of the set of
achievable rate pairs.

**Problem.** Determine $\mathcal{C}_{\mathrm{IC}}^{\mathrm{FB}}(P_1, P_2, h_{12}, h_{21})$ exactly.
The central target is the **symmetric feedback sum capacity**
$$C_{\mathrm{sum}}^{\mathrm{FB}}(\mathrm{SNR}, \mathrm{INR}) = \max\{R_1 + R_2 : (R_1, R_2) \in \mathcal{C}_{\mathrm{IC}}^{\mathrm{FB}}(P, P, h, h)\},$$
with $\mathrm{SNR} = P$ and $\mathrm{INR} = h^2 P$. An answer is an exact formula (or a single-letter
expression evaluable to arbitrary precision) for $C_{\mathrm{sum}}^{\mathrm{FB}}$ at any nontrivial
finite operating point, such as $\mathrm{SNR} = \mathrm{INR} = 10$ or $\mathrm{INR} = \mathrm{SNR}^2$.

## Background

Feedback cannot increase the capacity of a point-to-point memoryless channel, but in interference
networks it can turn the channel into a cooperative, relay-like system. Kramer (2002) showed that
feedback strictly enlarges the capacity region of the Gaussian IC. Suh and Tse (2011) then found
the feedback capacity region to within a constant number of bits, using block-Markov
decode-and-forward with interference refinement for achievability and dependence-balance and genie
outer bounds for the converse. The exact region is still unknown at every finite SNR.

This entry complements the catalog entry `gaussian-interference-channel` (the same channel without
feedback, known to within one bit) and the entry `dmbc-with-feedback` (feedback in broadcast
channels).

**Related questions.** (i) A single-letter characterization of the capacity region of the general
discrete memoryless interference channel with feedback. (ii) The exact region with global feedback,
where both transmitters see $(Y_1, Y_2)$.

## What is known

- **Feedback helps (Kramer 2002, with correction 2004).** Feedback strictly enlarges the capacity
  region of the Gaussian IC, even yielding an unbounded multiplicative capacity gain at high INR
  when $\mathrm{INR} \gg \mathrm{SNR}$.
- **Constant gap (Suh–Tse 2011).** $\mathcal{C}_{\mathrm{IC}}^{\mathrm{FB}}$ is characterized to
  within a universal constant gap of $2$ bits per user (refined to $1$ bit in several regimes), via
  block-Markov decode-and-forward / interference-refinement schemes and dependence-balance / genie
  outer bounds.
- **Linear deterministic model (Suh–Tse 2011).** For the linear deterministic IC with feedback the
  exact capacity region is known.
- **Further outer and inner bounds.** Sahai, Aggarwal, Yuksel and Sabharwal (2013) studied the
  two-user Gaussian IC with output feedback.
- **Open gap.** Closing the remaining $1$–$2$-bit gap, to obtain the exact region or even the exact
  symmetric sum capacity at finite SNR (for example $\mathrm{SNR} = \mathrm{INR} = 10$ or
  $\mathrm{INR} = \mathrm{SNR}^2$), is open, as is the single-letter characterization of the general
  discrete memoryless IC with feedback.
- **Pitfalls.** Unlike for point-to-point DMCs, feedback gives unbounded capacity gains in
  strong and very strong interference by turning the IC into a relay-aided cooperative channel. Do
  not confuse per-link output feedback ($Y_1 \to$ Tx 1, $Y_2 \to$ Tx 2) with global feedback
  ($(Y_1, Y_2)$ to both transmitters).

## References

- G. Kramer, "Feedback strategies for white Gaussian interference networks," IEEE Trans. Inf.
  Theory, 2002 (and "Correction," IEEE Trans. Inf. Theory, 2004).
- C. Suh and D. N. C. Tse, "Feedback capacity of the Gaussian interference channel to within 2
  bits," IEEE Trans. Inf. Theory, 2011.
- A. Sahai, V. Aggarwal, M. Yuksel, and A. Sabharwal, "On the capacity of the two-user Gaussian
  interference channel with output feedback," IEEE Trans. Inf. Theory, 2013.
