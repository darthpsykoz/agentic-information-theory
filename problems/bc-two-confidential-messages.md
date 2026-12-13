---
id: bc-two-confidential-messages
title: Capacity Region of the Broadcast Channel with Two Mutually Confidential Messages
summary: A transmitter sends a private message to each of two receivers, and each message must stay secret from the other receiver. With one confidential message the answer has been known since 1978, and the Gaussian multi-antenna case is solved, but for general discrete channels the region is open.
status: attempted
category: security-privacy
posed_by: Ruoheng Liu, Ivana Marić, Predrag Spasojević and Roy D. Yates
posed_year: 2008
tags: [physical-layer-security, broadcast-channel, confidential-messages, wiretap-channel, marton-coding, capacity-region]
lean_status: pending
---

## Statement

Let $p(y_1, y_2 \mid x)$ be a two-receiver discrete memoryless broadcast channel (DM-BC) with
finite alphabets $\mathcal{X}, \mathcal{Y}_1, \mathcal{Y}_2$. The transmitter sends independent
uniform messages $M_1 \in \{1, \dots, 2^{nR_1}\}$ to receiver 1 and
$M_2 \in \{1, \dots, 2^{nR_2}\}$ to receiver 2, using a stochastic encoder
$p(x^n \mid m_1, m_2)$. Receiver $j$ outputs $\hat{M}_j(Y_j^n)$. A rate pair $(R_1, R_2)$ is
achievable if
$$
\Pr[\hat{M}_1 \ne M_1 \text{ or } \hat{M}_2 \ne M_2] \to 0, \qquad
\tfrac{1}{n} I(M_1; Y_2^n) \to 0, \qquad \tfrac{1}{n} I(M_2; Y_1^n) \to 0,
$$
that is, each private message is kept confidential from the other receiver. The **secrecy
capacity region** $\mathcal{C}_{\mathrm{2C}}$ is the closure of the achievable pairs.

**Problem.** Determine a single-letter (computable) characterization of $\mathcal{C}_{\mathrm{2C}}$
for general DM-BCs. An answer is a single-letter region with finite auxiliary alphabets proved
equal to $\mathcal{C}_{\mathrm{2C}}$, or a proof that the Liu–Marić–Spasojević–Yates
Marton-with-binning inner bound is (or is not) tight.

## Background

Csiszár and Körner (1978) determined the capacity region of the broadcast channel with one
confidential message: a common message $M_0$ for both receivers and a private message $M_1$ for
receiver 1 kept secret from receiver 2. Making *both* private messages confidential couples
Marton's broadcast coding with wiretap binning, and the resulting inner and outer bounds do not
meet. The Gaussian MIMO version is solved, so the open case is the general discrete one, where
the broadcast channel without secrecy is itself open (catalog entry `broadcast-channel`).

The catalog entry `multi-receiver-wiretap-channel` concerns a common confidential message
against an external eavesdropper, and `gaussian-mimo-bc-common-message-three-receivers` the
three-receiver Gaussian MIMO broadcast channel without secrecy constraints.

**Related questions.** (i) The three-receiver Gaussian MIMO broadcast channel with a common
message $M_0$ for all receivers, a message $M_1$ for receiver 1 confidential from receivers 2
and 3, and a message $M_2$ for receiver 2 confidential from receiver 3. (ii) The same problems
under joint secrecy against colluding receivers versus individual secrecy against each.

## What is known

- **One confidential message:** solved by Csiszár and Körner (1978) for the general DM-BC.
- **Two confidential messages, discrete case:** Liu, Marić, Spasojević and Yates (2008)
  established a Marton-with-wiretap-binning inner bound. It does not match the known outer
  bounds (Nair–El Gamal and Ekrem–Ulukus type) in general.
- **Two receivers, Gaussian MIMO:** solved completely via channel enhancement and a matrix
  entropy power inequality (Liu, Liu, Poor and Shamai 2010; Ekrem and Ulukus 2011).
- **Three receivers, Gaussian MIMO, with common and confidential messages:** inner and outer
  bounds do not match.
- **Pitfalls.** Distinguish joint secrecy against colluding eavesdroppers,
  $I(M_1; Y_2^n, Y_3^n) \to 0$, from individual secrecy,
  $I(M_1; Y_2^n) \to 0$ and $I(M_1; Y_3^n) \to 0$. The two-receiver Gaussian MIMO case with two
  confidential messages is solved (Liu, Liu, Poor and Shamai 2010).

## References

- I. Csiszár and J. Körner, "Broadcast channels with confidential messages," IEEE Trans. Inf.
  Theory, 1978.
- R. Liu, I. Marić, P. Spasojević, and R. D. Yates, "Discrete memoryless interference and
  broadcast channels with confidential messages," IEEE Trans. Inf. Theory, 2008.
- R. Liu, T. Liu, H. V. Poor, and S. Shamai, "A vector generalization of Costa's entropy-power
  inequality with applications," IEEE Trans. Inf. Theory, 2010.
- E. Ekrem and S. Ulukus, "The secrecy capacity region of the Gaussian MIMO multi-receiver
  wiretap channel," IEEE Trans. Inf. Theory, 2011.
