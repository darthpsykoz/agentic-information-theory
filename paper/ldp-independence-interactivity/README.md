# Collapse of Sequential Interactivity in Locally Private Independence Testing Across All Feasible Regimes

**Plain-language summary:** Under local differential privacy (LDP), each user randomizes their own data before sharing it with an analyst, and a central question is whether allowing later users to adapt their randomization to earlier messages (sequential interactivity) reduces the required number of samples compared to non-interactive protocols with shared public randomness. For testing statistical independence of two $k$-ary discrete random variables across the entire feasible range of total-variation distances $\alpha$—including the extreme near-one regime where standard small-distance reductions break down—we prove that sequential interactivity gives at most a universal constant-factor speedup over non-interactive protocols, with both complexities characterized up to constants by $\frac{1}{\varepsilon^2 R(k, \alpha)}$ for a purely geometric Frobenius variational functional $R(k, \alpha)$. We determine the exact feasibility threshold for alternatives, evaluate $1/R(k, \alpha)$ up to universal constants everywhere outside a narrow $k^{1/4}$-scale transition window, compute the exact closed-form curve $R(2, \alpha) = \alpha^2(1 + \alpha/2)^2$ for binary alphabets, and prove a universal deterministic barrier showing that no simple $d$-regular bipartite graph can break the $k^{1/4}$ transition scale.

## Files

- `main.tex` — Standalone *IEEE Transactions on Information Theory* preprint source.
- `references.bib` — Complete BibTeX bibliography formatted with `IEEEtran`.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger, primary-source verification log, and Lean 4 formalization tracking.

## Status

- **Editorial status:** `major-update` (Pass 1 draft and independent fresh-context Pass 2 adversarial referee audit complete; machine-checked Lean 4 formalization is pending).
- **Numerical verification:** All analytical bounds, exact $k = 2$ identities, $d$-regular graph barriers, and 4-swap martingale checks are reproducibly verified by `attempts/ldp-interactivity-separation/code/verify_ldp_audit_and_bounds.py`.
