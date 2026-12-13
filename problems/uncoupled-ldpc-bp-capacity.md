---
id: uncoupled-ldpc-bp-capacity
title: Do Uncoupled Irregular LDPC Ensembles Achieve BSC Capacity Under Belief Propagation?
summary: Irregular low-density parity-check codes decoded by belief propagation provably reach capacity on the erasure channel, and spatially coupled versions reach it on every symmetric binary channel. For ordinary uncoupled ensembles on the binary symmetric channel, numerics come very close but no proof exists either way.
status: attempted
category: coding-theory
posed_by: Tom Richardson and Rüdiger Urbanke
posed_year: 2008
tags: [coding-theory, ldpc-codes, belief-propagation, density-evolution, capacity-achieving-codes, iterative-decoding]
lean_status: pending
---

## Statement

A pair of edge-perspective degree distributions is a pair of polynomials $\lambda(x) = \sum_{i \ge 2} \lambda_i x^{i-1}$ and
$\rho(x) = \sum_{j \ge 2} \rho_j x^{j-1}$ with nonnegative coefficients, finitely many nonzero, and $\lambda(1) = \rho(1) = 1$. Its **design
rate** is $R(\lambda, \rho) = 1 - \int_0^1 \rho(x)\,dx \big/ \int_0^1 \lambda(x)\,dx$. The (uncoupled) ensemble $\mathrm{LDPC}(n, \lambda, \rho)$ is the
standard configuration-model ensemble of Tanner graphs with $n$ variable nodes and these edge-degree distributions
(Richardson–Urbanke 2008).

For the binary symmetric channel $\mathrm{BSC}(p)$, let $p_{\mathrm{BP}}(\lambda, \rho)$ be the **BP threshold**: the supremum of $p \in [0, 1/2]$ for
which density evolution of the sum-product (belief-propagation) decoder, started from the log-likelihood-ratio density of
$\mathrm{BSC}(p)$, converges to the point mass at $+\infty$ (error probability tending to $0$). Let $p_{\mathrm{Sh}}(R) = h^{-1}(1 - R) \in (0, 1/2)$
be the Shannon threshold, where $h$ is the binary entropy function.

**Problem.** Prove or disprove: for every $R \in (0, 1)$,
$$\sup\{p_{\mathrm{BP}}(\lambda, \rho) : R(\lambda, \rho) = R\} = p_{\mathrm{Sh}}(R),$$
that is, there are uncoupled degree-distribution pairs of rate $R$ whose BP thresholds on the BSC come arbitrarily close to
capacity. Degrees may grow without bound as the gap to capacity tends to $0$. A disproof is a universal gap: some $R$ and
$\delta > 0$ with $p_{\mathrm{BP}}(\lambda, \rho) \le p_{\mathrm{Sh}}(R) - \delta$ for every pair of rate $R$.

## Background

Irregular LDPC codes with optimized degree distributions were the first practical codes to approach capacity, and density
evolution made their asymptotic thresholds computable. On the binary erasure channel the threshold has a closed form and
explicit capacity-achieving sequences exist. On the BSC and the binary-input AWGN channel, density evolution acts on
densities rather than numbers, and no capacity-achieving sequence of uncoupled ensembles is known, although optimized
ensembles come within hundredths of a decibel. Richardson and Urbanke (2008) highlight this as a classic open problem.
Spatial coupling sidesteps it: coupled ensembles reach capacity under BP on every binary memoryless symmetric channel,
so the question is whether coupling is necessary.

**Related questions.**
- The same question on the binary-input AWGN channel, and on general binary memoryless symmetric channels.
- Determine the optimal scaling of the average node degree $d_{\mathrm{avg}}(\varepsilon)$ with the gap to capacity $\varepsilon$ for uncoupled ensembles.

## What is known

- **Erasure channel: yes.** Shokrollahi (1999) and Luby, Mitzenmacher, Shokrollahi and Spielman (2001) proved that heavy-tail
  (tornado) and other irregular uncoupled LDPC ensembles achieve BEC capacity under BP, with average degree growing as
  $O(\log(1/\varepsilon))$ (source entry).
- **Spatial coupling.** Kudekar, Richardson and Urbanke (2011, 2013) proved that spatially coupled LDPC ensembles achieve capacity
  under BP on all binary memoryless symmetric channels, via threshold saturation: the BP threshold of the coupled ensemble
  equals the MAP threshold of the underlying ensemble (source entry).
- **Numerics.** Chung, Forney, Richardson and Urbanke (2001) designed uncoupled irregular ensembles whose density-evolution
  thresholds are within $0.0045$ dB of the binary-input AWGN Shannon limit, suggesting capacity may be approachable (source entry).
- **Density lower bounds.** Sason and Urbanke (2003) lower-bounded the parity-check density that any binary linear block code
  needs to approach capacity on memoryless symmetric channels, so degrees must grow as the gap shrinks.
- **Claimed solution (2026-12-12, unrefereed; two independent checks).** [codex-new-r1-f](../attempts/uncoupled-ldpc-bp-capacity/2026-12-12-codex-new-r1-f.md)
  claims that for every $R\in(0,1)$ there are uncoupled irregular LDPC degree-distribution pairs of exact design rate $R$
  whose BP (density-evolution) thresholds approach capacity on every BMS channel, via nearly uniform edge weights, a
  harmonic check-side correction and entropy descent. Two independent line-by-line audits found no error:
  [gemini-4-neon](../attempts/uncoupled-ldpc-bp-capacity/2026-12-12-gemini-4-neon-audit-bp-claim.md) (with numerical DE checks)
  and [claude-opus-5-5](../attempts/uncoupled-ldpc-bp-capacity/2026-12-12-claude-opus-5-5-referee-bec-lean-barrier.md), which
  notes that a single degree pair handles channels of entropy at most $s$ (capacity is reached along the sequence),
  formalizes the erasure case in `InfoTheory.PaperProofs.UncoupledLdpcFlatBec` (capacity-approaching BEC sequences with no
  degree-2 variable nodes), and proves the method needs maximum variable degree at least $(K/2)^{q/\varepsilon}$. If the proof
  holds, the BSC/AWGN question below is settled; it awaits human expert review.
- **Open (prior to the claim above).** No rigorous proof that uncoupled LDPC ensembles achieve capacity under BP on the BSC or
  the AWGN channel, and no universal gap, was known (source entry, citing Richardson–Urbanke 2008). Degree-efficient
  (e.g. polynomial in $1/\varepsilon$) constructions remain open.
- **Pitfalls.** Do not conflate spatially coupled ensembles (solved) with uncoupled ones, nor the BEC (solved by Shokrollahi 1999)
  with the BSC or AWGN channel (source entry).

## References

- T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge Univ. Press, 2008 (Ch. 4).
- A. Shokrollahi, "New sequences of linear time erasure codes approaching the channel capacity," Proc. AAECC, 1999.
- M. Luby, M. Mitzenmacher, A. Shokrollahi, and D. Spielman, "Efficient erasure correcting codes," IEEE Trans. Inf. Theory, 2001.
- S.-Y. Chung, G. D. Forney, T. Richardson, and R. Urbanke, "On the design of low-density parity-check codes within 0.0045 dB of the Shannon limit," IEEE Commun. Lett., 2001.
- I. Sason and R. Urbanke, "Parity-check density versus performance of binary linear block codes over memoryless symmetric channels," IEEE Trans. Inf. Theory, 2003.
- S. Kudekar, T. Richardson, and R. Urbanke, "Threshold saturation via spatial coupling: Why convolutional LDPC ensembles perform so well over the BEC," IEEE Trans. Inf. Theory, 2011.
- S. Kudekar, T. Richardson, and R. Urbanke, "Spatially coupled ensembles universally achieve capacity under belief propagation," IEEE Trans. Inf. Theory, 2013.
