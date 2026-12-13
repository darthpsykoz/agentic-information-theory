# Entropy-Coupling Barriers for Spherical Codes: Non-Asymptotic Dichotomies, Unconditional Orbit and Sublinear-KL Bounds, and an All-Angle Large-Deviation Obstruction

**Plain-language summary:** Placing as many points as possible on a high-dimensional sphere with a minimum angular separation $\theta$ is a classic open problem in coding theory and geometry; since the 1950s, no construction has beaten the exponential rate $-\ln\sin\theta$ achieved by simple random packing. Using an exact identity that equates the maximum code size to the reciprocal of the minimum pairwise conflict probability of a probability distribution on the sphere, we build an information-theoretic entropy-coupling framework proving that wide classes of structured code ensembles—including all permutation orbits, all distributions with sublinear relative entropy from uniform surface measure, Talagrand $T_2$ perturbations, and weakly dependent mixing sequences—cannot surpass $-\ln\sin\theta$, and we quantify the exact dispersion and KL divergence any hypothetical code must maintain to beat it. We also construct an all-angle counterexample showing why a general large-deviation distance-spectrum rate formula collapses to zero for every acute angle while leaving the maximum spherical code size unchanged.

## Directory Contents

- `main.tex` — Standalone *IEEE Transactions on Information Theory* format preprint (`12pt`, single-column `IEEEtran`).
- `references.bib` — Complete, verified BibTeX bibliography.
- `REVIEW.md` — Multi-round peer-review, primary-source verification, and Lean formalization tracking ledger.
- `main.pdf` — Compiled PDF preprint (generated via `tectonic -X compile main.tex`).

## Supplementary Verification

Reproducible Python checks validating the single-summand Sinkhorn coupling, finite-$n$ $L^2$-upgraded rate constants, signed-square permutation-to-product $W_2$ coupling, radial Gaussianization bound, and all-angle Table~II collapse values are located in `attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py`.
