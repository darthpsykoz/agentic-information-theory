---
id: covert-broadcast-channel-capacity
title: Covert Capacity Region of the Broadcast Channel and Other Multiuser Covert Channels
summary: Covert communication hides the fact that anything is sent, which limits a sender to about the square root of the blocklength in bits. The constant is known for one user and for multiple-access channels, but not for two receivers sharing one sender without a secret key, nor for fading or general quantum channels.
status: attempted
category: security-privacy
posed_by: Vincent Y. F. Tan and Si-Hyeon Lee; Keerthi S. K. Arumugam and Matthieu R. Bloch
posed_year: 2019
tags: [covert-communication, square-root-law, broadcast-channel, resolvability, low-probability-of-detection, multiuser]
lean_status: pending
---

## Statement

Let $W(y_1, y_2, z \mid x)$ be a discrete memoryless channel with finite alphabets, two
legitimate receivers $Y_1, Y_2$ and a warden $Z$, and an innocent input symbol
$x_0 \in \mathcal{X}$. Write $Q_x = W_Z(\cdot \mid x)$ for the warden's output law and assume
$Q_x \ll Q_{x_0}$ for every $x$, with $Q_x \ne Q_{x_0}$ for some $x$. Over $n$ channel uses the
transmitter sends independent uniform messages $M_1$, $M_2$ of sizes $|\mathcal{M}_{1,n}|$,
$|\mathcal{M}_{2,n}|$ to receivers 1 and 2, with no secret key shared with either receiver.
Let $\widehat{Q}^n$ be the warden's induced output distribution. A pair $(L_1, L_2)$ of
nonnegative reals is **achievable** for covertness level $\delta > 0$ if there are codes with
$$
\Pr[\hat{M}_1(Y_1^n) \ne M_1 \text{ or } \hat{M}_2(Y_2^n) \ne M_2] \to 0, \qquad
D\big(\widehat{Q}^n \,\big\|\, Q_{x_0}^{\otimes n}\big) \le \delta, \qquad
\liminf_{n \to \infty} \frac{\log |\mathcal{M}_{j,n}|}{\sqrt{n \delta}} \ge L_j \ (j = 1, 2).
$$

**Problem.** Determine the keyless covert capacity region, the closure of the achievable pairs
$(L_1, L_2)$, for general two-receiver DM broadcast channels. Even the degraded DM broadcast
channel without shared keys is open. An answer is a single-letter region proved equal to the
closure.

## Background

The square-root law (Bash, Goeckel and Towsley 2013) says that when the warden cannot tell
transmission from silence, only $\Theta(\sqrt{n})$ bits can be sent in $n$ channel uses. For
one user over a DMC the constant, and the secret-key rate needed to reach it, are known exactly
(Wang, Wornell and Zheng 2016; Bloch 2016), and second-order terms are the subject of the catalog
entry `covert-communication-second-order`. In multiuser networks the users share the warden's
covertness budget, so the scaling constants $L_1, L_2, \dots$ trade off against each other.

For the multiple-access channel this tradeoff is known: no conventional sum-rate constraint
appears in the $\sqrt{n}$ regime, though the users share the covertness budget (Arumugam and
Bloch 2019). For broadcast channels without shared keys the exact region is open.

**Related questions.** (i) Covert interference channels, with two or more transmitters sharing
the warden's noise floor. (ii) Noncoherent fading channels without channel-state information at
the transmitter or with unknown channel states. (iii) Keyless quantum and bosonic covert
communication over general non-commuting CPTP channels: the exact tradeoff between covert
throughput and keyless resolvability.

## What is known

- **Square-root law:** Bash, Goeckel and Towsley (2013) for AWGN.
- **Single-user DMC:** Wang, Wornell and Zheng (2016) and Bloch (2016) derived the exact covert
  constant $L = \sqrt{2/\chi^2(Q_{x_1} \| Q_{x_0})}\; D\big(W_Y(\cdot \mid x_1) \,\|\, W_Y(\cdot \mid x_0)\big)$
  (binary input $\{x_0, x_1\}$), and the exact key-rate threshold via resolvability.
- **Multiple-access channel:** solved by Arumugam and Bloch (2019) for the $K$-user MAC.
- **Broadcast channel:** studied by Tan and Lee (2019) and Arumugam and Bloch (2019); the exact
  keyless region is unresolved.
- **Quantum and bosonic channels:** Bash et al. (2015), Bullock, Gagatsos, Guha and Bash (2020)
  and Gagatsos et al. (2020) treat bosonic thermal channels; exact keyless and multiuser regions
  remain unresolved.
- **Pitfalls.** Do not re-pose the covert MAC (Arumugam and Bloch 2019) or single-user DMC/AWGN
  first-order covert capacity (Wang, Wornell and Zheng 2016; Bloch 2016). When the innocent
  distribution $Q_{x_0}$ does not dominate $Q_{x_1}$ (absolute continuity fails), the square-root
  law breaks down and a positive rate, $\Theta(n)$ bits, becomes possible.

## References

- L. Wang, G. W. Wornell, and L. Zheng, "Fundamental limits of communication with low
  probability of detection," IEEE Trans. Inf. Theory, 2016.
- M. R. Bloch, "Covert communication over noisy channels: A resolvability perspective," IEEE
  Trans. Inf. Theory, 2016.
- K. S. K. Arumugam and M. R. Bloch, "Covert communication over a $K$-user multiple-access
  channel," IEEE Trans. Inf. Theory, 2019.
- M. S. Bullock, C. N. Gagatsos, S. Guha, and B. A. Bash, "Fundamental limits of quantum and
  optically-assisted covert communication," IEEE J. Sel. Areas Commun., 2020.
