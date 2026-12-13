# Sharp Fixed-Length Expansions Through $o(1)$ for Universal Redundancy and Regret Over Power-Law Envelope Classes

**Plain-language summary:** When compressing data from a countably infinite alphabet whose letter probabilities are bounded by a power law $P(j) \le C j^{-\alpha}$ ($\alpha > 1$, $C\zeta(\alpha) > 1$), previous work determined only the scaling rate $\Theta(n^{1/\alpha})$ of the unavoidable universal compression overhead. We derive exact fixed-length asymptotic expansions down to vanishing $o(1)$ error for both expected minimax redundancy $R_n(\Lambda_f)$ and worst-case Shtarkov regret $R_n^*(\Lambda_f)$. Unlike fixed finite alphabets or exponentially decaying envelopes, worst-case regret is strictly larger than expected redundancy already at leading order ($0 < A_c < A_s < \infty$, with $A_s/A_c \to e$ as $\alpha \downarrow 1$). Both expansions share a universal $-\frac{3}{4}\log n$ term and the continuous density $\rho(1)$ at total mass one of the random series $\sum_{j \ge 1} f_j U_j^2$ ($U_j$ i.i.d.\ uniform on $[0,1]$), while worst-case regret acquires a saddle-point correction $-\frac{1}{2}(\beta A_s)^2 n^{2\beta - 1}$ ($\beta = 1/\alpha$) that diverges for $1 < \alpha < 2$ and shifts the constant by $-\frac{1}{8}A_s^2$ at $\alpha = 2$.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
