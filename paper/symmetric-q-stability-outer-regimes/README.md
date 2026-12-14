# Symmetric $q$-Stability of Balanced Boolean Functions in Both Outer High-Noise Regimes

**Plain-language summary:** When many non-communicating parties observe independent noisy copies of the same uniformly random bit string and each applies a balanced Boolean function, the symmetric $q$-stability measures the probability that all parties output the same bit. Beyond the recently resolved dictator window $q \in [1/2, 9]$, we analyze the critical high-noise scaling $\rho = c/q$ as $q \to \infty$ and determine the exact odd-majority phase diagram, which cascades sharply through widths $1 \to 3 \to 5 \to \infty$. By proving a sharpened fourth-power Gaussian comparison bound for Rademacher sums together with an exact convex-Jensen binary entropy inequality and a three-regime local stability argument, we settle both outer high-noise regimes: dictators are strictly optimal at finite real $q \ge q_0$ across $0 < q\rho \le 3/2$ uniformly over all dimensions, while wide odd majorities are asymptotically optimal through order $O(q^{-2})$ with $\Omega(q^2)$ Fourier-support rigidity across $q\rho \ge 17/5$. This isolates the remaining open high-noise problem inside the compact transition window $q\rho \in (3/2, 17/5)$.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `labels.json` — generated label/citation index for cross-referencing.
- `REVIEW.md` — editorial review, Lean 4 formalization gate ledger, and primary-source verification record.

## Compilation

```bash
tectonic -X compile main.tex
```
