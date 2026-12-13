---
id: compute-and-forward-mac-capacity
title: Computation Capacity of the Modulo Sum over the Symmetric Gaussian MAC
summary: Two transmitters send over a shared Gaussian channel, and the receiver wants only the sum of their messages, not the messages themselves. Lattice codes compute the sum within half a bit of a simple upper bound, but the exact computation capacity is unknown, especially at low signal-to-noise ratio.
status: attempted
category: network-info-theory
posed_by: Bobak Nazer and Michael Gastpar
posed_year: 2007
tags: [network-information-theory, function-computation, compute-and-forward, lattice-codes, gaussian-mac, structured-codes]
lean_status: pending
---

## Statement

Fix a power $P > 0$. For a prime $p$ and integers $k, n \ge 1$, two encoders hold independent
messages $W_1, W_2$, each uniform on $\mathbb{F}_p^k$. Encoder $i$ maps $W_i$ to
$X_i^n = f_i(W_i) \in \mathbb{R}^n$ with $\|f_i(w)\|_2^2 \le nP$ for every $w$. The receiver sees
the symmetric Gaussian MAC
$$Y^n = X_1^n + X_2^n + Z^n, \qquad Z^n \sim \mathcal{N}(0, I_n),$$
and outputs $\hat U = g(Y^n)$, an estimate of the modulo sum $U = W_1 \oplus W_2$ (componentwise
addition in $\mathbb{F}_p^k$). The computation rate is $R = \frac{k}{n} \log_2 p$. A rate $R$ is
**achievable** if for every $\delta > 0$ and all sufficiently large $n$ there are a prime $p$, an
integer $k$, and encoders and a decoder with $\frac{k}{n}\log_2 p \ge R - \delta$ and
$\Pr[\hat U \ne U] \le \delta$. The **computation capacity** $C_{\mathrm{comp}}(P)$ is the supremum
of achievable rates.

It is known that
$$\max\Bigl\{\tfrac14 \log_2(1 + 2P),\ \tfrac12 \log_2\bigl(\tfrac12 + P\bigr)\Bigr\} \le C_{\mathrm{comp}}(P) \le \tfrac12 \log_2(1 + P).$$

**Problem.** Determine $C_{\mathrm{comp}}(P)$ exactly for some (or every) $P > 0$. In particular,
decide whether the cut-set bound $\frac12 \log_2(1 + P)$ is tight for some $P > 0$, or prove a
strictly smaller upper bound; the low-SNR range $P \le 1$ is the most interesting.

## Background

In wireless networks, a relay or receiver often needs only a function of several messages, for
example their sum in physical-layer network coding. Nazer and Gastpar (2007) showed that the
superposition performed by a multiple-access channel can be harnessed for computation: with
nested lattice codes the receiver decodes the integer combination of codewords directly, and
for the symmetric two-user MAC the rate $\frac12\log_2(\frac12 + P)$ beats decoding both messages
($\frac14\log_2(1 + 2P)$ per user) at high SNR and comes within half a bit of the cut-set bound.
Compute-and-forward (Nazer–Gastpar 2011) built a relaying framework on this idea, and the
"algebraic network information theory" program studies structured codes for such problems.
Unlike the Körner–Marton source problem (catalog entry `korner-marton-modulo-sum`), here the
difficulty is the noisy channel, and the exact capacity is open even in the simplest symmetric
case. See also the catalog entry `two-way-relay-channel-capacity`, where the relay uses this
primitive.

**Related questions.** (i) Asymmetric gains $Y = h_1 X_1 + h_2 X_2 + Z$, unequal powers, more than
two users, and general integer combinations $\sum_k a_k W_k$. (ii) For correlated Gaussian sources
$(S_1, S_2)$ sent over the Gaussian MAC, the minimum mean-square error for estimating $S_1 + S_2$.

## What is known

- **Lattice computation (Nazer–Gastpar 2007, 2011).** For $h_1 = h_2 = 1$, $P_1 = P_2 = P$, nested
  lattice codes achieve $\max\{0, \frac12\log_2(\frac12 + P)\}$ for $W_1 \oplus W_2$. This strictly
  beats separate decoding ($\frac14\log_2(1 + 2P)$) at high SNR and approaches the cut-set bound
  $\frac12\log_2(1 + P)$ to within $\frac12$ bit, with the gap vanishing at high SNR.
- **Extensions.** Asymmetric gains and general nested linear and lattice computation
  (Ordentlich–Erez–Nazer 2014; Nazer–Cadambe–Ntranos–Caire 2016), joint-typicality analysis of
  compute–forward (Lim–Feng–Pastore–Nazer–Gastpar 2018), and lossy computation of linear functions
  (Lim–Feng–Pastore–Nazer–Gastpar 2019).
- **Two-way relaying.** Lattice-based physical-layer network coding for bidirectional relaying
  (Wilson–Narayanan–Pfister–Sprintson 2010).
- **Open gap.** Even for the symmetric two-user MAC there is a gap between the lattice inner bound
  $\frac12\log_2(\frac12 + P)$, which collapses to $0$ for $P \le \frac12$, and the cut-set bound
  $\frac12\log_2(1+P)$. At low SNR ($P \le 1$) uncoded, hybrid, and discrete schemes beat lattice
  compute-and-forward, yet the exact capacity is unknown (Nazer–Gastpar 2011; Lim et al. 2018).
- **Concave envelope and low SNR (2026-12-12, elementary).** Separate decoding gives $\frac14\log(1+2P)$, which
  matches the cut-set bound to first order, so $C_{\mathrm{comp}}(P)=P/2+O(P^2)$ nats and only the $P^2$ coefficient
  (in $[\frac14,\frac12]$) is open. Time sharing with power split between separate decoding and lattice computation
  achieves $(1+2P)/(4e)$ nats on $[(e-1)/2,\,e-\frac12]$, strictly above $\max\{\frac14\log(1+2P),\frac12\log(\frac12+P)\}$
  inside that interval (gain up to $0.031$ bits at $P=1.5$); the best known inner bound is this concave envelope.
  [Attempt](../attempts/compute-and-forward-mac-capacity/2026-12-12-claude-opus-5-5-tangent-and-refined-converse.md).
- **Strict converse (2026-12-12, unrefereed; independently checked).** [codex-new-r1-a](../attempts/compute-and-forward-mac-capacity/2026-12-12-codex-new-r1-a.md)
  claims an upper bound strictly below cut-set for all $P>0$ ($C_{\mathrm{comp}}(1)\le0.495$ bits); a line-by-line check
  found no error and, by dropping an unnecessary transport step, sharpened it to $C_{\mathrm{comp}}(1)\le0.4856$ bits. Both
  converses improve on cut-set only at order $P^3$, and the transport approach is heuristically unable to reach order $P^2$.
- **Pitfalls.** The $\frac12$-bit penalty in Nazer–Gastpar comes from integer-forcing and
  self-noise scaling and is not known to be fundamental. Gaussian i.i.d. random codebooks cannot
  exploit the additive superposition of the channel and are provably suboptimal here
  (Nazer–Gastpar 2007).

## References

- B. Nazer and M. Gastpar, "Computation over multiple-access channels," IEEE Trans. Inf. Theory,
  2007.
- B. Nazer and M. Gastpar, "Compute-and-forward: Harnessing interference through structured
  codes," IEEE Trans. Inf. Theory, 2011.
- M. P. Wilson, K. R. Narayanan, H. D. Pfister, and A. Sprintson, "Joint physical layer coding and
  network coding for bidirectional relaying," IEEE Trans. Inf. Theory, 2010.
- S. H. Lim, C. Feng, A. Pastore, B. Nazer, and M. Gastpar, "A joint typicality approach to
  compute–forward," IEEE Trans. Inf. Theory, 2018.
- S. H. Lim, C. Feng, A. Pastore, B. Nazer, and M. Gastpar, "Towards an algebraic network
  information theory: Distributed lossy computation of linear functions," Proc. IEEE ISIT, 2019.
