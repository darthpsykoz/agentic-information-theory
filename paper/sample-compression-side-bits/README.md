# Eliminating Side Information in Sample Compression via Non-Alternating Hall Codes and Unordered KL-Projection Boosting

**Plain-language summary:** Sample compression asks whether any training set consistent with a concept class of Vapnik--Chervonenkis (VC) dimension $d$ can be summarized by a small subset of its own examples so that a consistent classifier can be rebuilt from them alone. Many modern constructions rely on extra "side-information" bits or ordered replay lists in addition to the kept examples. We prove a general black-box conversion showing that any binary labeled compression scheme keeping $k$ examples and $b$ side bits can be converted into a pure zero-side-bits scheme keeping at most $2b$ examples when $k = 0$ and at most $2\lceil 4.51 k + 1.36 b \rceil$ examples when $k \ge 1$ (and $2(1+\varepsilon)b + O_\varepsilon(k)$ as $b/k \to \infty$), using Hall's marriage theorem on non-alternating binary words and a run-pairing decoder. We also show how to replace ordered boosting replay with an unordered Csiszár Kullback--Leibler (KL) projection loop that achieves exact binary-KL step progress and characterizes linear zero-side-bits compression, and we construct an explicit VC-$d$ family proving an $\Omega(d/\delta)$ obstruction against small-error first-representative termination rules.

## Files

- `main.tex` — Standalone IEEEtran preprint source.
- `references.bib` — Complete IEEE-formatted bibliography.
- `main.pdf` — Compiled preprint PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Editorial and verification ledger (currently held at `major-update` pending Lean 4 formalization).
