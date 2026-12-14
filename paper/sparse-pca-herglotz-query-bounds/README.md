# Unconditional Total-Variation Lower Bounds for Sparse PCA via Herglotz Relative-Derivative Inequalities

**Plain-language summary:** Detecting a hidden sparse direction in noisy high-dimensional Gaussian data is a classic example of an information--computation gap: exhaustive search succeeds with far fewer samples than any known fast algorithm, yet prior computational lower bounds either assume the Planted Clique Hypothesis or restrict algorithms to moment-based low-degree tests. This preprint proves an unconditional, non-asymptotic total-variation lower bound for a much richer interactive measurement model---allowing adaptive linear projections followed by an adaptively chosen batch of polynomials with growing sum of degrees, arbitrary postprocessing, and even revealing the hidden signal afterward---across the general rectangular sparse PCA phase diagram. The proof introduces a new explicit-constant Herglotz relative-derivative inequality for Gaussian polynomials ($2D/(u+D)$ scalar, $191D/u$ vectorized), paired with an exterior-wedge moving gradient-span analysis and truncated Gaussian rotation integration by parts.

## Files

- `main.tex` — Standalone IEEE-style LaTeX manuscript (`IEEEtran`, `12pt`, single-column).
- `references.bib` — Complete IEEEtran BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, Paper-to-Lean map, and primary-source verification log.
