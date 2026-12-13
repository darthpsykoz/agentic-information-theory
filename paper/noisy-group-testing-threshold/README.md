# The Exact-Recovery Threshold of Symmetric-Noise Non-Adaptive Group Testing for Arbitrary Designs

**Plain-language summary:** In non-adaptive group testing, pooled binary tests are specified in advance to identify $k = \lfloor n^\theta \rfloor$ defective items among $n$, with each pooled test outcome flipped independently by a binary symmetric channel of crossover probability $p \in (0, 1/2)$. While exact thresholds were recently established for structured random ensembles such as i.i.d. Bernoulli, constant-column, and spatially coupled designs, it remained open whether clever inhomogeneous or correlated measurement matrices could require fewer tests. This preprint settles the exact-recovery capacity $C(\theta, p)$ for arbitrary deterministic or randomized non-adaptive designs across the entire parameter space $(\theta, p) \in (0, 1) \times (0, 1/2)$ with a strong converse. The proof pairs a $(k-1)$-support deletion comparison with a running-maximum convex minorant, Harris's correlation inequality, exponential tilting with Kolmogorov's maximal inequality, a Fourier--Walsh variance bound, exchangeable completion, and strict concavity on $[\ln 2, 1]$, matching the polynomial-time spatially coupled SPEX achievability threshold identically by convex duality and characterizing the complete three-regime phase diagram.

## Directory Contents

- `main.tex` — standalone IEEEtran preprint source.
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF preprint.
- `REVIEW.md` — peer-review, primary-source, and verification ledger.
