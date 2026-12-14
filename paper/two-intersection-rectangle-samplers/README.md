# Exact Rectangle-Sampling Costs for Two-Intersection Systems, Continuous Nonnegative-Threshold Communication, and Barriers for the Log-Rank Conjecture

**Plain-language summary:** A recent reformulation by Hambardzumyan, Lovett, and Shirley reduces the famous log-rank conjecture in communication complexity to separating two adjacent intersection sizes ($u$ versus $u + 1$) inside a universe of size $2u$. This paper determines the exact cost of promise-independent combinatorial rectangle samplers across all intersection parameters $(d, a, b)$ in both orientations, shows that favoring the larger intersection always dominates favoring the smaller one, extends the upper-layer sampler to continuous $[0, 1]^d$ nonnegative-threshold factorizations (recovering the classical nonnegative-rank communication bound at the zero-overlap boundary), and proves an exact barrier showing that promise-independent samplers cost $\Theta(u)$ on the middle-layer parameters whereas total families can be exponentially easier---with an explicit padded inner-product family whose tailored cost is $\log_2 u + \Theta(1)$.

## Files

- `main.tex` — Standalone IEEEtran preprint source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 formalization tracker.

## Reproducibility

Finite-instance numerical checks (exact $2^d$ enumeration of the red--blue color-marking sampler, exhaustive grid checks of both unique-disjointness embeddings, rank-cleanup trials, universal dominance checks, continuous $[0, 1]^d$ sampling checks, and padded $\mathrm{IP}_m$ totality/rank/SVD checks) are reproduced by `attempts/log-rank-conjecture/code/verify_log_rank_audit.py`. Standalone script coverage for the exhaustive weighted $\lambda = 4/3$ Lindsey checks ($m = 3, 4$) and outward-rounded Tables II--III is tracked in `REVIEW.md` alongside Lean 4 formalization.
