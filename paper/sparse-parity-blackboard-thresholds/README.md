# Exact Communication--Sample Thresholds for Learning Sparse Parities with Noise on a Blackboard

**Plain-language summary:** Suppose many distributed sensors each observe a random $n$-bit string together with a noisy parity of an unknown subset of $k$ coordinates, and each sensor may broadcast at most $b$ bits to a shared public blackboard. How many sensors are needed to identify the hidden parity? We show that the answer is governed by a single Fourier-concentration functional $F_b(n, k)$ measuring how much level-$k$ parity energy a $b$-bit summary can capture. For non-adaptive (simultaneous) protocols, we determine the exact number of sensors up to a universal constant factor of at most $12$ across all dimensions, sparsities, bit budgets, and noise rates (including the noiseless case). For fully adaptive interactive protocols, we prove a lower bound using reverse KL divergence under the uniform null with exponentially sharper small-noise dependence than quadratic Taylor bounds. We evaluate $\ln F_b(n, k)$ asymptotically in every bandwidth regime—matching an exact closed-form Bonami--Beckner hypercontractive envelope with a Krawtchouk Hamming-sphere code in the sublinear regime, and pinning down the exact Mrs.~Gerber polarization exponent in the linear-rate regime $b/n \to \delta$ via Gibbs tilting and chain-rule entropy splitting—and show that the $n^{\Omega(k)}$ communication barrier persists even when each sensor observes batches of up to $c\,k\ln n$ examples.

## Directory Contents

- `main.tex` — Standalone IEEE-style LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 formalization map.

## Current Status

In review/revision (`editorial_status: major-update`): Pass 2 independent adversarial AI referee audit and reproducible numerical cross-checks are complete; machine-checked Lean 4 formalization is pending.
