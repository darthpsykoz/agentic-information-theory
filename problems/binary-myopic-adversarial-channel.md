---
id: binary-myopic-adversarial-channel
title: Capacity of the Binary Myopic Adversarial Channel When the Jammer Sees Well
summary: A jammer may flip a fraction p of transmitted bits after watching the codeword through a noisy binary symmetric channel with crossover q. If the jammer sees poorly (q above p) the capacity is known; with deterministic codes and q below p it equals the omniscient rate. For stochastic encoders with q below p, neither the capacity nor its zero-rate threshold is known.
status: attempted
category: channel-capacity
posed_by: Anand D. Sarwate
posed_year: 2010
tags: [channel-capacity, adversarial-channel, myopic-adversary, arbitrarily-varying-channel, list-decoding, jamming]
lean_status: pending
---

## Statement

Fix $p, q \in (0, 1/2)$. A deterministic $(n, M)$ code is an encoder $f:[1:M]\to\{0,1\}^n$ and a decoder
$g:\{0,1\}^n\to[1:M]$, with no randomness shared between sender and receiver. The **myopic adversary**
knows the code. It observes $Z^n = X^n \oplus N^n$, where $X^n = f(m)$ and $N^n$ is i.i.d.
Bernoulli$(q)$, i.e. $X^n$ seen through $\mathrm{BSC}(q)$. It then chooses an error vector
$E^n = \psi(Z^n)$ (possibly randomized) of Hamming weight $\mathrm{wt}(E^n)\le pn$. The receiver sees
$Y^n = X^n \oplus E^n$. The code's average error is
$$P_e = \max_{\psi}\ \frac{1}{M}\sum_{m=1}^M \Pr\big[g(f(m)\oplus \psi(f(m)\oplus N^n)) \neq m\big],$$
the maximum taken over all adversary strategies obeying the weight constraint. A rate $R$ is achievable
if there are codes with $M \ge 2^{nR}$ and $P_e\to0$. The capacity $C_{\mathrm{myopic}}(p,q)$ is the
supremum of achievable rates.

**Problem.** Determine $C_{\mathrm{myopic}}(p,q)$ throughout the regime $0 < q < p < 1/2$. A concrete
first target is the **zero-rate threshold** $p_0(q) = \sup\{p : C_{\mathrm{myopic}}(p,q) > 0\}$ for
$q\in(0,1/2)$. It interpolates between $p_0(0) = 1/4$ and $p_0(1/2) = 1/2$.

Variants (maximal instead of average error, or a stochastic encoder with private randomness) can have
different capacities when $q<p$, so an answer must state which model it addresses.

*Catalog note (2026-12-12).* For the deterministic-encoder model stated above, the regime $q<p$ is already reduced to a known problem: Dey, Jaggi and Langberg (IEEE T-IT 2019, Thm. III.2) show that for $q<p$ the capacity equals the omniscient rate $R(2p)$ (the open binary-code rate problem of `gilbert-varshamov-binary`). Hence $p_0(q)=\max\{1/4,q\}$ for deterministic codes. Two independent 2026-12-12 attempts re-derive this. The genuinely open question is the **stochastic-encoder** variant (private encoder randomness), where the zero-rate threshold is only known to lie in $[\max\{1/4,q\},\,1/(4(1-q))]$. See "What is known".

## Background

Adversarial channel models sit between Shannon's random noise and Hamming's worst-case errors. When
the jammer sees nothing ($q = 1/2$), it is an oblivious adversary and the channel is an arbitrarily
varying channel. Its capacity is $1 - H_2(p)$ (Csiszár and Narayan 1988); see the catalog entry
`avc-deterministic-maximal-error` for the open maximal-error AVC question. When the jammer sees
everything ($q = 0$), the problem is the worst-case Hamming-error problem. Its capacity is the unknown
optimal rate of binary codes with relative distance $2p$; see the catalog entry
`gilbert-varshamov-binary`.

The myopic model interpolates between these two extremes. It was introduced by Sarwate (2010). Dey,
Jaggi and Langberg (IEEE T-IT 2019; arXiv 2016) showed that a sufficiently myopic jammer is no better than a blind one: when
$q > p$, the capacity is the oblivious value. For a jammer that sees well ($q < p$), the jammer can
partly infer the codeword and push it towards a confusable one. Upper and lower bounds in that regime
are far apart.

## What is known

- **Blind extreme.** At $q = 1/2$ the capacity is $1-H_2(p)$ (Csiszár and Narayan 1988).
- **Omniscient extreme.** At $q = 0$ the capacity equals the unknown combinatorial rate $R(2p)$ of
  binary codes with relative minimum distance $2p$ (source entry; see `gilbert-varshamov-binary`).
- **Sufficiently myopic is blind.** Whenever $q > p$, $C_{\mathrm{myopic}}(p,q) = 1 - H_2(p)$ (Dey, Jaggi
  and Langberg, IEEE T-IT 2019, arXiv:1610.01287). In some asymmetric and erasure variants this holds even slightly
  below $q = p$ (source entry).
- **Gaussian analogue.** Zhang, Vatedka, Jaggi and Sarwate (2018, arXiv:1801.05951) established the
  corresponding regimes for quadratically constrained Gaussian myopic channels, with nontrivial upper
  bounds via symmetrization and "babble-and-push" attacks when the jammer sees well.
- **Causal and erasure variants.** Budkuley, Jaggi and Sarwate (2020) studied myopic adversaries with
  causal or erasure constraints.
- **Deterministic encoders, $q<p$ (Dey–Jaggi–Langberg, IEEE T-IT 2019, Thm. III.2).** The capacity equals the omniscient rate $R(2p)$, so $p_0(q)=\max\{1/4,q\}$; the source entry describing $p_0$ as unknown is outdated for this model.
- **Open regime: stochastic encoders.** For stochastic encoders and $0<q<p<1/2$ no exact capacity formula is known; upper bounds (babble-and-push, Plotkin-type symmetrization) and list-decoding lower bounds diverge. The zero-rate threshold lies in $[\max\{1/4,q\},1/(4(1-q))]$, the upper end from Budkuley et al. (ISIT 2020, proof sketched).
- **Stochastic codes reduce to a message-aware jammer (2026-12-12, unrefereed; core inequality Lean-checked).** A posterior-spoofing attack (draw $x'$ from the jammer's posterior given $z$, flip $z\oplus x'$) has error at least $\tfrac12\varepsilon_J-\Pr[\mathrm{Bin}(n,q)>pn]$ for every stochastic code and decoder, where $\varepsilon_J$ is the jammer's message-decoding error; so for $q<p$ every reliable code lets the jammer decode the message, and average-error, maximal-error and message-aware-jammer capacities coincide. $1/(4(1-q))$ is exactly the limit of memoryless symmetrisation attacks. Open: $q=p$ for stochastic codes. [codex attempt](../attempts/binary-myopic-adversarial-channel/2026-12-12-codex-new-r1-g.md), [attempt](../attempts/binary-myopic-adversarial-channel/2026-12-12-claude-opus-5-5-posterior-spoofing.md); `InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing`.
- **Pitfall.** Private encoder randomness (stochastic encoding) and deterministic encoding can give
  sharply different capacities when $q < p$. With deterministic encoding the jammer can infer part of
  the codeword's identity from $Z^n$. Always specify whether stochastic encoding or common randomness is
  permitted (source entry).

## References

- I. Csiszár and P. Narayan, "The capacity of the arbitrarily varying channel revisited: Positivity,
  constraints," IEEE Trans. Inf. Theory, 1988.
- A. D. Sarwate, "Coding against myopic adversaries," IEEE ITW, 2010.
- B. K. Dey, S. Jaggi, and M. Langberg, "Sufficiently myopic adversaries are blind," IEEE Trans. Inf.
  Theory, 2019 (arXiv:1610.01287).
- Y. Zhang, S. Vatedka, S. Jaggi, and A. D. Sarwate, "Quadratically constrained myopic adversarial
  channels," IEEE Trans. Inf. Theory (arXiv:1801.05951), 2018.
- A. J. Budkuley, S. Jaggi, and A. D. Sarwate, "Myopic adversarial channels with causal or erasure
  constraints," IEEE ISIT, 2020.
