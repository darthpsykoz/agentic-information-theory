# Uniform Reverse Comparison Between Euclidean Sphere Packings and Spherical Codes: Finite-Dimension Bounds, Exact Small-Angle Equivalence, and Two-End Transfer

**Plain-language summary:** Determining how densely equal spheres can be packed in high-dimensional Euclidean space is a classic open problem whose exponential density rate has remained trapped between $-1$ and roughly $-0.599$ bits per dimension since 1978. While it has long been known that upper bounds on spherical codes transfer directly to upper bounds on Euclidean sphere packings, the reverse direction lacked a dimension-uniform inequality that remains controlled as the minimum angular separation shrinks to zero. By combining a dual-regime latitude-band projection with an eviction argument on a large flat torus and exact spherical-cap outer-volume bounds, we prove a sharpened finite-dimension reverse inequality valid for all dimensions $n \ge 2$ and all angles $\theta \in (0, \pi)$, establishing exact asymptotic equivalence between Euclidean sphere-packing density and small-angle spherical codes along every shrinking angle sequence regardless of decay rate. We further prove that our asymptotic comparison function $F(d, s)$ is the exact geometric limit of all single-sphere eviction-cap methods, and derive sharp two-end transfer windows showing that the resulting Minkowski-beating spherical-code threshold is unattainable for all angles $\theta \ge 51.0746^\circ$ (including the $60^\circ$ kissing angle), whereas any Euclidean upper bound strictly below the Kabatiansky--Levenshtein exponent automatically beats the Kabatiansky--Levenshtein spherical-code bound across an explicit small-angle interval.

## Directory Contents

- `main.tex` — Standalone *IEEE Transactions on Information Theory* format preprint (`12pt`, single-column `IEEEtran`).
- `references.bib` — Complete, verified BibTeX bibliography.
- `REVIEW.md` — Multi-round peer-review, primary-source verification, and Lean formalization tracking ledger.
- `main.pdf` — Compiled PDF preprint (generated via `tectonic -X compile main.tex`).

## Supplementary Verification

Reproducible Python checks validating the Wallis/Wendel/Gautschi normalization bounds, exact spherical-cap and lune volume inequalities, finite-$n$ Table~II bounds, and two-end Table~III crossover angles are located in `attempts/sphere-packing-density-exponent/code/verify_audit_and_extensions.py`.
