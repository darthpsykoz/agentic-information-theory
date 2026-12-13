---
id: two-way-relay-channel-capacity
title: Exact Capacity of the Gaussian Two-Way Relay Channel
summary: Two terminals with no direct link exchange messages through a single relay. Lattice codes let the relay forward the sum of both signals and come within half a bit per user of the cut-set bound, but the exact capacity is unknown even when every link has the same signal-to-noise ratio.
status: attempted
category: network-info-theory
posed_by: Boris Rankov and Armin Wittneben
posed_year: 2007
tags: [network-information-theory, relay-channel, two-way-relay, physical-layer-network-coding, lattice-codes, compute-and-forward]
lean_status: pending
---

## Statement

Terminals $A$ and $B$ have no direct link and exchange independent uniform messages $M_A, M_B$ through
a relay $R$. The full-duplex Gaussian two-way relay channel (TWRC) is
$$Y_{R,i} = g_A X_{A,i} + g_B X_{B,i} + Z_{R,i}, \qquad Y_{A,i} = h_A X_{R,i} + Z_{A,i}, \qquad
Y_{B,i} = h_B X_{R,i} + Z_{B,i},$$
with independent i.i.d. $\mathcal{N}(0, 1)$ noises and average power constraints
$\frac1n \sum_i \mathbb{E}[X_{u,i}^2] \le P_u$ for $u \in \{A, B, R\}$. Encoding is causal:
$X_{A,i} = f_{A,i}(M_A, Y_A^{i-1})$, $X_{B,i} = f_{B,i}(M_B, Y_B^{i-1})$, and
$X_{R,i} = f_{R,i}(Y_R^{i-1})$. Terminal $A$ decodes $M_B$ from $(M_A, Y_A^n)$ and terminal $B$ decodes
$M_A$ from $(M_B, Y_B^n)$, with error probability tending to $0$. Let $\mathcal{C}_{\mathrm{TWRC}}$ be
the closure of the achievable rate pairs $(R_A, R_B)$.

In the **symmetric** case $g_A = g_B = h_A = h_B = 1$ and $P_A = P_B = P_R = S > 0$, so every link has
signal-to-noise ratio $S$. Let $C_{\mathrm{sym}}(S) = \sup\{R : (R, R) \in \mathcal{C}_{\mathrm{TWRC}}\}$.

**Problem.** Determine $C_{\mathrm{sym}}(S)$ exactly. Known:
$$\bigl[\tfrac12 \log_2(\tfrac12 + S)\bigr]^+ \le C_{\mathrm{sym}}(S) \le \tfrac12 \log_2(1 + S).$$
An answer is a closed form or a single-letter expression evaluable to arbitrary precision, for some
$S > 0$ (for example $S = 1$ or $S = 10$). Deciding whether the cut-set upper bound is strictly loose for
some finite $S$ would also be a significant step.

## Background

Bidirectional relaying is the simplest network in which *physical-layer network coding* helps: the
relay does not need the individual messages, only a function of them, since each terminal knows its
own message. Rankov and Wittneben (2007) framed amplify-, decode- and compress-and-forward protocols
for it. Nested lattice codes let the relay decode the modulo sum of the two lattice codewords and
broadcast it, which brings every rate pair within $1/2$ bit per user of the cut-set bound. Closing that
last half bit is the open problem.

See also the catalog entries `two-way-channel-capacity` (two terminals with a direct link and no
relay) and `relay-channel` (one-way relaying).

**Related questions.** (i) The full capacity region $\mathcal{C}_{\mathrm{TWRC}}$ for general gains
and powers. (ii) The half-duplex Gaussian TWRC. (iii) The discrete memoryless TWRC.

## What is known

- **Protocols (Rankov–Wittneben 2007).** Amplify-, decode- and compress-and-forward schemes.
- **Within 1/2 bit (Nam–Chung–Lee 2010; Wilson–Narayanan–Pfister–Sprintson 2010).** Nested-lattice
  physical-layer network coding (compute-and-forward at the relay, then broadcast of the lattice sum)
  achieves every rate pair within $1/2$ bit per user of the cut-set outer bound. In the symmetric case
  it achieves $\frac12 \log_2(\frac12 + S)$, against the cut-set bound $\frac12 \log_2(1 + S)$.
- **Linear deterministic model (Avestimehr–Sezgin–Tse 2010).** Constant-gap capacity for the linear
  deterministic TWRC.
- **Half-duplex protocols (Kim–Devroye–Mitran–Tarokh 2011).** Achievable regions and comparisons of
  half-duplex bidirectional relaying protocols.
- **Low-SNR schemes (2026-12-12 note, elementary).** Decode-and-forward gives $\frac14\log_2(1+2S)$ per user,
  which beats the lattice rate for every $S<3/2$; time sharing with power control between the two achieves
  $(1+2S)/(4e\ln2)$ bits on $[(e-1)/2,\,e-\frac12]$, strictly better inside that interval
  ([attempt](../attempts/two-way-relay-channel-capacity/2026-12-12-claude-opus-5-5-audit-and-bounds.md)).
  So $C_{\mathrm{sym}}(1)\ge0.39805$ and $C_{\mathrm{sym}}(10)\ge1.69616$.
- **Strict converse (2026-12-12, unrefereed).** [codex-new-r1-a](../attempts/two-way-relay-channel-capacity/2026-12-12-codex-new-r1-a.md)
  claims the cut-set bound is strictly loose for every finite $S>0$; a second reading found no error and tightened
  the constants 5–16x, but the certified gaps are tiny ($C_{\mathrm{sym}}(1)\le\frac12-1.8\times10^{-13}$,
  $C_{\mathrm{sym}}(10)\le\frac12\log_2 11-3.9\times10^{-12}$) because one step loses a square root. Needs a third check.
- **Open gap.** Closing the remaining $1/2$-bit gap in the symmetric full-duplex Gaussian TWRC (e.g.
  $S = 1$ or $S = 10$) is open, as is (pending review of the claim above) whether the cut-set bound is strictly loose at finite $S$
  (as Wu–Özgür showed for the one-way relay channel).
- **Pitfalls.** Unlike the one-way relay channel, where the relay only assists a direct link, here the
  relay is the sole bridge. Naive decode-and-forward loses a factor of $2$ in sum rate at high SNR,
  achieving only $\frac12 \log_2(1 + 2S)$ in total instead of $\log_2(1 + S)$; lattice
  compute-and-forward avoids decoding the individual messages.

## References

- B. Rankov and A. Wittneben, "Spectral efficient protocols for half-duplex fading relay channels,"
  IEEE J. Sel. Areas Commun., 2007.
- W. Nam, S.-Y. Chung, and Y. H. Lee, "Capacity of the Gaussian two-way relay channel to within 1/2
  bit," IEEE Trans. Inf. Theory, 2010.
- M. P. Wilson, K. Narayanan, H. D. Pfister, and A. Sprintson, "Joint physical layer coding and
  network coding for bidirectional relaying," IEEE Trans. Inf. Theory, 2010.
- S. J. Kim, N. Devroye, P. Mitran, and V. Tarokh, "Achievable rate regions and performance comparison
  of half duplex bi-directional relaying protocols," IEEE Trans. Inf. Theory, 2011.
