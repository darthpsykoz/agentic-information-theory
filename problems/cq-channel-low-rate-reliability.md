---
id: cq-channel-low-rate-reliability
title: Low-Rate Reliability Function of Classical–Quantum Channels
summary: When classical messages are sent with quantum states, how fast can the error probability of the best codes fall with block length? Above a critical rate the answer was recently settled. Below it, even the limit at rates near zero is unknown for channels whose output states are mixed.
status: attempted
category: quantum-info
posed_by: Alexander S. Holevo; Marco Dalai
posed_year: 2000
tags: [classical-quantum-channel, reliability-function, error-exponent, expurgated-bound, sphere-packing, second-order-asymptotics]
lean_status: pending
---

## Statement

A **classical–quantum (cq) channel** is a map $W: x\mapsto\rho_x$ from a finite alphabet $\mathcal{X}$
to density operators on a finite-dimensional Hilbert space $\mathcal{H}$. An $(n,M)$ code is a list of
codewords $x^n(1),\dots,x^n(M)\in\mathcal{X}^n$ and a POVM $\{\Lambda_1,\dots,\Lambda_M\}$ on
$\mathcal{H}^{\otimes n}$. Message $m$ is sent as $\rho_{x^n(m)} = \rho_{x_1(m)}\otimes\dots\otimes\rho_{x_n(m)}$,
and its error probability is $1-\operatorname{tr}(\Lambda_m\rho_{x^n(m)})$. Let $P_e^*(n,R)$ be the least
maximal error probability of an $(n,\lceil 2^{nR}\rceil)$ code. The **reliability function** is
$$E(R) = \lim_{n\to\infty}-\tfrac1n\log P_e^*(n,R)$$
(with $\limsup$ and $\liminf$ versions if the limit is not known to exist), for $0<R<C(W)$, where $C(W)$
is the Holevo capacity.

**Problem.** Determine $E(R)$ for rates $0<R<R_{\mathrm{cr}}$ below the critical rate, for general
(mixed-state) cq channels. A concrete first target is the zero-rate limit. Suppose $C_0(W)=0$, i.e.
$\operatorname{tr}(\rho_x\rho_{x'})>0$ for all $x,x'$. Decide whether
$$\lim_{R\to0^+}E(R) \;=\; \max_{P}\ -\sum_{x,x'}P(x)P(x')\log\operatorname{tr}\big(\sqrt{\rho_x}\sqrt{\rho_{x'}}\big),$$
the zero-rate value of the expurgated lower bound for cq channels (Holevo 2000). For classical channels
this equality is the Shannon–Gallager–Berlekamp zero-rate theorem.

*Catalog note (2026-12-12):* this zero-rate target is already answered "yes" in the published literature (Dalai, IEEE T-IT 59(12), 2013, Theorem 13, eq. (91)); the open part is $E(R)$ on $0<R<R_{\mathrm{cr}}$. See "What is known".

## Background

The reliability function gives the exponential rate at which the error probability of optimal codes
decays. For classical discrete memoryless channels it is known at rates above the critical rate and at
rate zero. In between it is open even for the binary symmetric channel; see the catalog entries
`bsc-reliability-function` and `dmc-zero-rate-error-exponent`. For cq channels both ends were harder.
Dalai (2013) proved the quantum sphere-packing bound, and Renes (2025) proved a matching lower bound
above the critical rate. So the high-rate regime is now settled for all cq channels.

Below the critical rate only expurgated lower bounds and straight-line or Lovász-theta-type upper bounds
at zero rate are available. Classically, the zero-rate exponent is settled by the Shannon–Gallager–Berlekamp
argument. For cq channels with mixed output states, the analogous statement is open (source entry).

**Related question (second-order quantum capacity).** For a quantum channel $\mathcal{N}$ and error
$\varepsilon\in(0,1)$, determine the second-order expansion
$nQ(\mathcal{N})+\sqrt n\,V(\mathcal{N},\varepsilon)+o(\sqrt n)$ of the largest entanglement-transmission
code size, in qubits. The concrete target is the degradable qubit amplitude damping channel
$\mathcal{A}_\gamma$, $\gamma\in(0,1/2)$, and then general degradable channels. The exact dispersion is
known for the qubit dephasing channel, with partial results for erasure (Tomamichel, Berta and Renes
2016). Beigi, Datta and Leditzky gave second-order achievability via the coherent-information variance.
The second-order *classical* capacity of image-additive channels is known (Tomamichel and Tan 2015).
See also the catalog entry `quantum-capacity-single-letter`.

## What is known

- **Sphere-packing upper bound.** $E(R)\le E_{\mathrm{sp}}(R)$ for cq channels, with $E_{\mathrm{sp}}$ in
  Petz–Rényi divergence form (Dalai 2013). Cheng, Hsieh and Tomamichel (2019) refined quantum
  sphere-packing bounds with polynomial prefactors.
- **High rates settled.** Renes (2025, arXiv:2407.11118) proved a tight random-coding lower bound
  matching $E_{\mathrm{sp}}(R)$ for all general mixed-state cq channels at $R\ge R_{\mathrm{cr}}$. So
  $E(R)=E_{\mathrm{sp}}(R)$ there.
- **Zero rate settled (Dalai 2013).** For every cq channel with no two orthogonal states, $\lim_{R\to0^+}E(R)$ equals the zero-rate expurgated value $\max_P-\sum P(x)P(x')\log\operatorname{tr}\sqrt{\rho_x}\sqrt{\rho_{x'}}$ (Dalai, IEEE T-IT 2013, Theorem 13; present in arXiv:1201.5411 v3–v5). The source entry describing this as open is outdated.
- **Low rates.** Below $R_{\mathrm{cr}}$ the known bounds are expurgated lower bounds (Dalai and Winter 2017) and sphere-packing/zero-rate upper bounds; no cq straight-line bound is known. The high-rate result also has an independent proof by Li and Yang (arXiv:2407.12403).
- **Exact sub-critical windows for pure-state binary channels (2026-12-12, unrefereed).** A binary-input converse ([codex-new-r1-h](../attempts/cq-channel-low-rate-reliability/2026-12-12-codex-new-r1-h.md), Claim 1, independently checked) and, conditionally on that attempt's imported Krawtchouk lemma, interval arithmetic give $E(R)=\log\frac{2}{1+c^2}-R$ on an explicit interval strictly below $R_{\mathrm{cr}}$ for pure-state binary cq channels with overlap $c\in[0.4699,0.999]$; the unknown fraction of $(0,R_{\mathrm{cr}})$ vanishes like $O(\delta\log1/\delta)$, $\delta=1-c^2$ (sketch). [Attempt](../attempts/cq-channel-low-rate-reliability/2026-12-12-claude-opus-5-5-pure-state-window.md).
- **Second-order asymptotics.** For the classical capacity of cq (image-additive) channels the exact
  dispersion is known (Tomamichel and Tan 2015). For quantum capacity, the exact dispersion is known for
  the qubit dephasing channel, with partial results for erasure (Tomamichel, Berta and Renes 2016).
  Second-order achievability via the coherent-information variance is due to Beigi, Datta and Leditzky.
  General degradable channels, including amplitude damping, are open (source entry).
- **Pitfall.** Do not state the high-rate ($R\ge R_{\mathrm{cr}}$) cq reliability function as open; Renes
  (2025, arXiv:2407.11118) closed it for all general cq channels. The open reliability problem is the
  low-rate regime $R<R_{\mathrm{cr}}$ (source entry).

## References

- A. S. Holevo, "Reliability function of general classical-quantum channel," IEEE Trans. Inf. Theory,
  2000.
- M. Dalai, "Lower bounds on the probability of error for classical and classical–quantum channels,"
  IEEE Trans. Inf. Theory, 2013.
- M. Tomamichel and V. Y. F. Tan, "Second-order asymptotics for the classical capacity of image-additive
  quantum channels," Comm. Math. Phys., 2015.
- M. Tomamichel, M. Berta, and J. M. Renes, "Quantum coding with finite resources," Nat. Commun., 2016.
- H.-C. Cheng, M.-H. Hsieh, and M. Tomamichel, "Quantum sphere-packing bounds with polynomial
  prefactors," IEEE Trans. Inf. Theory, 2019.
- J. M. Renes, "Tight lower bound on the error exponent of classical–quantum channels," IEEE Trans. Inf.
  Theory (arXiv:2407.11118), 2025.
