# Capacity of the Discrete-Time Wiener Phase-Noise Channel to Within 0.900 Bits

**Plain-language summary:** In wireless and optical links, imperfect oscillators cause the carrier phase to wander like a random walk, creating a channel with memory whose exact capacity is unknown at finite signal-to-noise ratio (SNR). Previously, the tightest uniform gap between computable upper and lower capacity bounds across all transmit powers and phase-drift variances was $6.65$ bits (later quoted as $7.36$ bits). By tracking the conditional output entropy along an isotropic heat flow on a high-dimensional torus via a new circular Bayes--Fisher identity and Riccati recursion, paired with a score-projected duality converse, we prove explicit upper and lower bounds whose uniform gap is strictly below $0.900$ bits across all powers and phase-drift variances, vanishes in the low-drift limit, and matches Lapidoth's exact high-SNR asymptote via a two-component mixture converse. We also establish a parameter-uniform $O((\ln m)/m)$ block-genie approximation theorem showing that capacity is effectively computable to arbitrary accuracy from $m$-symbol optimizations.

## Contents

- `main.tex` — Standalone *IEEEtran* preprint manuscript.
- `references.bib` — Complete IEEE-formatted bibliography.
- `main.pdf` — Compiled manuscript PDF.
- `labels.json` — Generated cross-reference and citation label map.
- `REVIEW.md` — Peer-review ledger, four-axis rubric, primary-source verification log, and Lean 4 formalization status.

## Compilation and Verification

Compile the manuscript with Tectonic:

```bash
tectonic -X compile main.tex
```

Run the independent 36-digit outward-rounded interval and exact rational polynomial certificate (standard library only) from the repository root:

```bash
python3 attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py
```

## Status

Currently held at `editorial_status: major-update` pending machine-checked Lean 4 formalization of the analytic theorems (fresh-context Pass-2 adversarial review completed).
