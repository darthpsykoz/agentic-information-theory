# Finite-Precision Lattice Recovery, Side-Information Strong Converses, and Complex Obstructions in Gaussian Phase Retrieval

**Plain-language summary:** In phase retrieval, one tries to reconstruct an unknown real or complex signal from the squared magnitudes of random linear measurements, without seeing their signs or phases. This preprint establishes a unified explicit-constant projection tail bound and uses it to map three boundaries of noiseless Gaussian phase retrieval: (1) a deterministic polynomial-time slide-reduction lattice algorithm that exploits all surplus real measurements to recover the signal using strictly sublinear precision ($o(d)$ bits per entry at any fixed oversampling ratio above $1$), alongside a matching Minkowski lower bound; (2) exponential strong converses at square designs ($m \le d$) with side information, showing that real recovery resists up to $1 - 1/(2\ln 2) \approx 0.27865$ bits per coordinate (matching a new folded-Gaussian conditional sign-entropy bound) whereas complex recovery resists *every* finite linear side-information rate; and (3) a structural obstruction proving that direct single-vector approximate shortest-vector decoding over Gaussian integers fails with high probability in the complex setting at every oversampling ratio above $1$.

## Files

- `main.tex` — Standalone IEEEtran preprint source.
- `references.bib` — Complete IEEEtran BibTeX bibliography.
- `main.pdf` — Compiled preprint PDF.
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 coverage map.

## Status

Currently in **Pass 2 (`major-update`)** — independent fresh-context adversarial review complete; held pending formal Lean 4 kernel verification of the analytical theorems under §1.6.
