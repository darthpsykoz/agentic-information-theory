---
id: qldpc-fault-tolerance-overhead
title: Optimal Space–Time Overhead of Constant-Space Fault-Tolerant Quantum Computation
summary: Quantum LDPC codes allow fault-tolerant quantum computation with only a constant factor more qubits, at the price of extra time. Logarithmic time overhead is achievable and constant total overhead is ruled out (2026 preprint). Is less than logarithmic time overhead possible for wide circuits, and what is the threshold?
status: attempted
category: quantum-info
posed_by: Daniel Gottesman
posed_year: 2014
tags: [quantum-information, fault-tolerance, quantum-ldpc-codes, overhead, noise-threshold]
lean_status: pending
---

## Statement

Consider fault-tolerant simulation of an arbitrary ideal quantum circuit on $k$ logical qubits of
depth $D$ (size $S = kD$) by a physical circuit subject to local stochastic noise of rate $p > 0$,
with logical failure probability at most $\varepsilon$. Let
$\Sigma_{\mathrm{space}}(k, D, \varepsilon)$ be the ratio of the number of physical qubits to $k$
and $\Sigma_{\mathrm{time}}(k, D, \varepsilon)$ the ratio of the physical circuit depth to $D$,
minimized over schemes (for instance those based on constant-rate quantum LDPC codes) and taken
in the worst case over circuits of the given width and depth.

**Problem.** Determine the optimal tradeoff between $\Sigma_{\mathrm{space}}$ and
$\Sigma_{\mathrm{time}}$ for $p$ below threshold. Central target: at constant space overhead
$\Sigma_{\mathrm{space}} = O(1)$, decide whether time overhead $o(\log(S/\varepsilon))$ is
achievable for wide circuits (width $k$ large compared with depth $D$), or prove that a
logarithmic time overhead is unavoidable in every width–depth regime. An answer is a scheme
achieving sub-logarithmic time overhead at constant space overhead for some regime of wide
circuits, or a matching lower bound covering all regimes.

## Background

Gottesman (2014) showed that constant-rate quantum LDPC codes make constant space overhead
possible for fault-tolerant quantum computation, at the cost of polynomial time overhead, and
subsequent work has steadily reduced the time cost. A 2026 preprint shows that the cumulative
spacetime overhead cannot be constant in general, so with constant space overhead some growth in
time is necessary; what remains is to pin down the exact tradeoff across circuit shapes. The
problem sits next to the catalog entries `quantum-ldpc-rate-distance` (code parameters) and
`von-neumann-noisy-circuit-threshold` (thresholds for classical noisy circuits).

**Related question (from the source).** Determine the circuit-level noise threshold
$p_{\mathrm{th}}^{\mathrm{qLDPC}}$ achievable at constant space overhead, closing the
orders-of-magnitude gap between rigorous analytical qLDPC thresholds (about $10^{-6}$ to
$10^{-4}$) and numerical and surface-code thresholds (about $10^{-2}$).

## What is known

- **Constant space overhead:** constant-rate qLDPC codes with $\Omega(\log n)$ distance give
  $O(1)$ space overhead for fault-tolerant memory and computation, with polynomial time overhead
  (Gottesman 2014). Fawzi, Grospellier and Leverrier (2018) gave linear-time decoding for quantum
  expander codes with $d = \Theta(\sqrt{n})$.
- **Reducing the time overhead at constant space:** quasi-polylogarithmic time overhead via
  concatenated quantum Hamming codes (Yamasaki and Koashi 2024); polylogarithmic time overhead
  with qLDPC codes (Tamiya, Koashi and Yamasaki 2024, arXiv:2411.03683); logarithmic time
  overhead (Nguyen and Pattison 2024, arXiv:2411.03632). Han and Liu (2026) eliminate
  subpolylogarithmic factors via qLTC-protected distillation (source).
- **Lower bounds:** geometric-connectivity lower bounds (Bravyi, Poulin and Terhal 2010; Baspin and
  Krishna 2022). Bharti, Haug and Tanggara (2026, arXiv:2608.26272, unrefereed preprint) prove
  that constant cumulative spacetime overhead is impossible in general, establishing an
  unavoidable logarithmic overhead factor.
- **Thresholds:** rigorous analytical circuit-level qLDPC thresholds are around $10^{-6}$ to
  $10^{-4}$, against numerical and surface-code thresholds around $10^{-2}$ (source).
- **Pitfalls (source):** constant space overhead for quantum memory is solved (Gottesman 2014;
  Fawzi, Grospellier and Leverrier 2018), and general $O(1)$ cumulative spacetime overhead is ruled
  out (Bharti, Haug and Tanggara 2026, preprint). Classical decoding latency and
  syndrome-extraction errors must not be ignored when comparing with code-capacity thresholds.

## References

- D. Gottesman, "Fault-tolerant quantum computation with constant overhead," Quantum Inf.
  Comput., 2014.
- O. Fawzi, A. Grospellier, and A. Leverrier, "Constant overhead quantum fault-tolerance with
  quantum expander codes," FOCS, 2018.
- H. Yamasaki and M. Koashi, "Time-efficient constant-space-overhead fault-tolerant quantum
  computation," Nature Physics, 2024.
- Q. T. Nguyen and C. A. Pattison, "Quantum fault tolerance with constant-space and
  logarithmic-time overheads," arXiv:2411.03632, 2024.
- S. Tamiya, M. Koashi, and H. Yamasaki, "Polylog-time- and constant-space-overhead
  fault-tolerant quantum computation with quantum low-density parity-check codes,"
  arXiv:2411.03683, 2024.
- Bharti, Haug, and Tanggara, "Fault-tolerant quantum computation cannot be achieved
  with constant spacetime overhead," arXiv:2608.26272, 2026 (unrefereed).
