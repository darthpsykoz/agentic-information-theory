# Exact Capacity Phase Transition, Infinite Support, and Omission Structure of the Binary Single-Duplication Sticky Channel

**Plain-language summary:** When binary bits pass through an elementary sticky channel in which each bit is independently duplicated with probability $p \in (0, 1)$, consecutive identical runs never disappear and the capacity reduces to maximizing mutual information per unit expected input run length. We determine the complete structural phase diagram of this capacity problem: for every $p \in (0, 1)$, the unique optimal run-length distribution has infinite support (disproving finite-support attainment) and achieves an exact second-order expansion near $p = 1$; up to a sharp threshold $p_* \in (0.116921059105, 0.116921059106)$, the Cheraghchi–Ribeiro convex-dual upper bound is exact and the optimizer uses every positive run length (certifying $0.740562685327 < C_{\mathrm{dup},1}(1/10) < 0.740562685328$ bits per input bit); above $p_*$, the dual bound is strictly loose with a super-exponentially vanishing capacity gap as $p \downarrow p_*$, and throughout $(p_*, 1/3]$ the optimal distribution omits infinitely many run lengths while retaining infinitely many active lengths.

## Files

- `main.tex` — Standalone IEEEtran manuscript (12pt single-column).
- `references.bib` — Complete IEEEtran BibTeX bibliography (14 verified references, 0 uncited).
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review and editorial verification ledger.
