---
id: dirty-paper-wiretap-channel
title: Secrecy Capacity of the Wiretap Channel with Noncausal State (Dirty-Paper Wiretap Channel)
summary: A sender knows in advance the interference that will hit both the intended receiver and an eavesdropper, and wants to communicate secretly. Without an eavesdropper the interference costs nothing (dirty-paper coding), but with secrecy the exact capacity is unknown, even for simple Gaussian parameters.
status: attempted
category: security-privacy
posed_by: Yanling Chen and A. J. Han Vinck; Chaiyod Mitrpant, A. J. Han Vinck, and Yuan Luo
posed_year: 2006
tags: [security-privacy, wiretap-channel, physical-layer-security, gelfand-pinsker, dirty-paper-coding, channel-state]
lean_status: pending
---

## Statement

A transmitter sends a confidential message $M$, uniform on $\{1, \dots, 2^{nR}\}$, over the Gaussian
**dirty-paper wiretap channel**
$$Y_i = X_i + S_i + Z_{Y,i}, \qquad Z_i = X_i + S_i + Z_{Z,i},$$
where $Y$ is the legitimate receiver's output and $Z$ the eavesdropper's. The state $S_i \sim
\mathcal{N}(0, Q)$ and the noises $Z_{Y,i} \sim \mathcal{N}(0, N_Y)$, $Z_{Z,i} \sim \mathcal{N}(0, N_Z)$
are i.i.d. and mutually independent. The whole state sequence $S^n$ is known **noncausally** to the
encoder only, so $X^n = f(M, S^n)$ (possibly randomized), with $\frac1n \sum_{i=1}^n \mathbb{E}[X_i^2]
\le P$. A rate $R$ is achievable if the receiver decodes $M$ from $Y^n$ with error probability tending
to $0$ and $\frac1n I(M; Z^n) \to 0$. Let $C_s(P, Q, N_Y, N_Z)$ be the supremum of achievable rates.

**Problem.** Determine $C_s(P, Q, N_Y, N_Z)$ exactly, as a closed form or a single-letter expression
evaluable to arbitrary precision. The concrete target is the single point $P = Q = N_Y = 1$,
$N_Z = 2$, where it is open.

## Background

Without secrecy, Gel'fand and Pinsker (1980) found the capacity of a channel with state known
noncausally at the encoder, and Costa (1983) showed that in the Gaussian case the known interference
costs nothing: $C = \frac12 \log_2(1 + P/N_Y)$. With an eavesdropper, the state plays two roles. It
is interference to be cancelled at the legitimate receiver, and it is natural interference that can
confuse the eavesdropper. As a result, positive secrecy capacity can exist even when the eavesdropper
has the better channel ($N_Y > N_Z$).

The general discrete memoryless model is a state-dependent wiretap channel $P(y, z \mid x, s)$ with
i.i.d. state $S^n \sim P_S^n$ known noncausally at the transmitter only. See also the catalog entries
`wiretap-channel-compound-secrecy` and `wiretap-with-feedback-capacity`.

**Related questions.** (i) A single-letter characterization of the secrecy capacity of the general
discrete memoryless wiretap channel with noncausal state at the encoder. (ii) The same questions under
strong secrecy, $I(M; Z^n) \to 0$. (iii) The causal-state case (the encoder sees only $S^i$) and
two-sided state cases, which are distinct and also largely open.

## What is known

- **No secrecy (Gel'fand–Pinsker 1980; Costa 1983).** Capacity is solved completely; in the Gaussian
  case $C = \frac12 \log_2(1 + P/N_Y)$, completely cancelling $S$.
- **Achievable secrecy rate (Chen–Vinck 2008).** Combining Gel'fand–Pinsker binning with wiretap
  randomization achieves
  $R_s = \max \bigl[I(U; Y) - \max\{I(U; S), I(U; Z)\}\bigr]^+$, refined via state-as-key / indirect
  secrecy by Mitrpant–Vinck–Luo (2006) and Liu–Chen (2007).
- **State can help secrecy.** Unlike in Costa's dirty paper problem, $S$ can act as interference
  against the eavesdropper, so positive secrecy capacity can exist even when $N_Y > N_Z$ (Chen–Vinck
  2008; Mitrpant–Vinck–Luo 2006).
- **Special cases and strong secrecy (Goldfeld–Cuff–Permuter 2016–2019).** Special degraded / causal
  cases are resolved, together with strong-secrecy versions of the achievability results.
- **Outer bounds.** Tightened outer bounds were derived by Bunnag–Khisti and Chia–El Gamal.
- **Open gap.** For both the general discrete memoryless model and the scalar Gaussian model
  ($N_Y < N_Z$ or $N_Y \ge N_Z$, with finite $Q > 0$), the Chen–Vinck inner bounds and the
  multi-auxiliary outer bounds do not match. $C_s(P, Q, N_Y, N_Z)$ is open even for
  $P = Q = N_Y = 1$, $N_Z = 2$.
- **Pitfalls.** Naive Costa precoding $U = X + \alpha S$ optimized for $Y$ alone is suboptimal,
  because $S$ simultaneously helps confuse the eavesdropper.

## References

- Y. Chen and A. J. H. Vinck, "Wiretap channel with side information," IEEE Trans. Inf. Theory, 2008.
- C. Mitrpant, A. J. H. Vinck, and Y. Luo, "An achievable region for the Gaussian wiretap channel
  with side information," IEEE Trans. Inf. Theory, 2006.
- W. Liu and B. Chen, "Wiretap channel with side information," IEEE ISIT, 2007.
- Z. Goldfeld, P. Cuff, and H. H. Permuter, "Wiretap channels with random states non-causally
  available at the encoder," IEEE Trans. Inf. Theory, 2019.
