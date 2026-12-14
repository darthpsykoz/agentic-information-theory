# Universal Sample-Complexity Barriers for Differentially Private Gaussian Mean Estimation Under Log-Concave Perturbation

**Plain-language summary:** Estimating the mean of a high-dimensional Gaussian distribution with unknown covariance under differential privacy can be done statistically with nearly $d$ samples using slow exponential-time methods, whereas the fastest known affine-invariant polynomial-time Gaussian mechanism requires roughly $d\log(1/\delta)/\varepsilon$ samples. This note proves that the multiplicative $d\log(1/\delta)/\varepsilon$ barrier is not specific to Gaussian noise: it holds universally for every public-seed test-and-release mechanism that perturbs its output by any spherically symmetric log-concave noise distribution (including spherical Laplace and uniform-ellipsoid noise), both with affine equivariance and—up to a $\log^2(1/\delta)$ factor—without equivariance. The proof combines a five-line log-concave tail cancellation lemma, an elementary radial tail bound, Anderson–Borell trace control, and Lie-algebraic Stein score identities, and clarifies the structural obstacles behind both the $\log^2 L$ gap and heavy-tailed (Cauchy) perturbations.

## Files

- `main.tex` — Standalone IEEEtran Note manuscript source.
- `references.bib` — Complete BibTeX bibliography formatted in IEEEtran style.
- `main.pdf` — Compiled PDF preprint.
- `labels.json` — Auto-generated label and citation index (refreshed by the compilation check).
- `REVIEW.md` — Peer-review and verification ledger (Pass-2 independent adversarial referee audit complete; held at `major-update` strictly pending Lean 4 formalization under §1.6).

## Compilation

Compile cleanly with Tectonic:

```bash
tectonic -X compile main.tex
```

Reproducible numerical checks for all explicit constants, matrix derivatives, radial tail inequalities, Anderson–Borell trace bounds, and Cauchy tail ratios are provided in `attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py`.
