# Weighted Collision Barriers and Density-Estimation Lower Bounds for Three-Player Number-on-Forehead Set Disjointness

**Plain-language summary:** In three-player number-on-the-forehead set disjointness, three players hold $n$-bit strings representing subsets of $\{1, \dots, n\}$, each seeing the other two players' strings but not their own, and must decide via a public blackboard whether the three sets share a common element. Even for three players, a wide polynomial gap separates the best randomized lower bound $\Omega(\sqrt{n})$ from the linear upper bound $O(n)$. We develop a weighted collision-versus-prediction method that proves $\Omega(n)$ lower bounds whenever the transcript probabilities can be approximated cheaply by a two-party subprobability estimator running on the two separate inputs visible to the output player. Along the way, we sharpen the product-distribution rectangle corruption constant to $3\sqrt{2}\sqrt{|D|/n}$ via a tight $3/4$ algebraic product-shift inequality, specialize the criterion for silent-output-player protocols to a conditional $\chi^2$-divergence threshold $(1 - 2\varepsilon)^2 - o(1)$ (which evaluates exactly to $2^{\dim(U_x \cap V_y)} - 1$ for simultaneous binary linear messages), and show via $\chi^2$ data processing that majority amplification cannot bypass the ratio-$2$ ceiling. Conversely, using $O(\sqrt{n})$-bit multi-copy $\mathbb{F}_2$ and single-copy $\mathbb{F}_{2^d}$ simultaneous linear sketches reduced from finite-field matrix rank testing, we prove that uniform subprobability estimation itself requires $\Omega(n)$ auxiliary bits, pinpointing an inherent barrier to density-ratio reweighting.

## Directory Contents

- `main.tex` — Standalone IEEE-style LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 formalization map.

## Current Status

In review/revision (`editorial_status: major-update`): Pass 1 drafting, Pass 2 independent fresh-context adversarial referee audit, and reproducible finite-dimensional numerical checks are complete; machine-checked Lean 4 formalization is pending.
