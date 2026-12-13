# Unbounded Regularization Horizons for Fixed-Dimensional Quantum Channels

**Plain-language summary:** Unlike classical channel capacity, which can be computed from a single channel use, the quantum capacity of a noisy quantum channel is defined by maximizing coherent information over arbitrarily large entangled blocks of channel uses. Prior work showed that no single blocklength suffices when the channel dimension is allowed to grow, leaving open whether a fixed universal blocklength might always suffice for small fixed-dimensional channels such as qubit-to-qubit channels. This paper proves that no uniform finite regularization horizon exists for any fixed finite input and output dimensions $(d_1, d_2)$ with $\min(d_1, d_2) \ge 2$---and hence a uniform finite horizon exists if and only if $\min(d_1, d_2) = 1$. For a simple one-parameter family of highly biased qubit Pauli channels combining strong phase damping with weak bit-flip noise, an $X$-basis repetition code achieves quantum capacity $\Omega(\delta^2)$, while a new uniform log-determinant short-block converse bounds the total $k$-letter coherent information by $O(z^2 \ln(1/z))$ uniformly in $k$ whenever $z = 4k\delta^2 \le 1/2$. Together these bounds show that the smallest blocklength approximating quantum capacity uniformly within additive error $\eta > 0$ over all channels of dimension $(d_1, d_2)$ grows at least as $\frac{7}{500}\cdot 2^{-35}/\eta \approx 4.07\times 10^{-13}/\eta$, and that the ratio of quantum capacity to $k$-letter coherent information diverges for every fixed $k$. The purity-based mixing-penalty lemma and conditional quantitative horizon deductions are kernel-verified in Lean 4, while formalization of the analytic channel estimates remains ongoing.

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF.
- `REVIEW.md` — Peer-review ledger, primary-source log, and Paper-to-Lean verification map.
