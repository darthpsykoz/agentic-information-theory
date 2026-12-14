# Schur-Square Classification, Sharp Length Thresholds, and Elliptic Rigidity of Long Non-GRS MDS Codes

Standalone *IEEE Transactions on Information Theory* full-paper preprint (`editorial_status: major-update`, Pass~2 independent adversarial referee audit complete; held pending Lean~4 formalization).

**Plain-language summary:** Generalized Reed--Solomon (GRS) codes are the standard optimal error-correcting (MDS) codes, and over large odd finite fields they are uniquely identified among long codes by having the smallest possible quadratic-product ("Schur square") dimension $2k - 1$. This paper classifies long non-GRS MDS codes at the next two Schur-square strata ($2k$ and $2k + 1$), cleanly separating completely unconditional geometric and arithmetic theorems from results that depend on recent 2026 preprints. Unconditionally, we prove a secant-avoidance projection lemma for rational normal curves, establish an exact Waterhouse trace correction for the maximum even order of elliptic curves over odd fields $q = p^m$ (fixing a one-unit discrepancy in recent elliptic-code length formulas at fields such as $q = 5^5$ and $q = 5^{19}$), prove an exact-size monotone coupling lemma for restricted triple sums, construct explicit non-GRS MDS codes of length $(q+5)/2$ in every dimension $k \ge 4$ showing the elliptic classification cutoff $(q+7)/2$ cannot be lowered, and prove a structural dichotomy at dimension $2k + 1$ separating quadric surfaces at $k = 4$ from genus-at-most-two curves at $k \ge 5$. Combined with a $3$-sumset lemma and quadratic-hull classification, these tools eliminate deep-hole preprints entirely for $k = 4$ ($q \ge 205$), at maximal length $q + 1$ ($q \ge 307$), and for maximum $h(C) = 2k$ length up to $k \le \lfloor\sqrt{q}\rfloor$ ($q \ge 289$), while slashing general-$k$ thresholds from $q \ge 10^6$ down to $q \ge 3415$ and $q \ge 24583$.

## Files
- `main.tex` — standalone LaTeX manuscript source.
- `references.bib` — verified BibTeX bibliography.
- `main.pdf` — compiled preprint PDF.
- `REVIEW.md` — peer-review, primary-source verification, and Lean-coverage ledger.
