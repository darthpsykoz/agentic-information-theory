# A Certified Lower Bound on the Optimal Cost of Witsenhausen's Counterexample

**Plain-language summary:** Witsenhausen's 1968 counterexample is the founding puzzle of decentralized control. One controller sees a random Gaussian number and may nudge it, paying for the size of the nudge. A second controller sees the nudged number only through noise and must guess it, paying for the guessing error. The first controller can make the second one's job easier by nudging the number into a few well-separated levels, but nobody knows the best way to do this or what the smallest total cost is. At the standard test point, the best strategies found by computer search cost about 0.1669, while the best proven lower bounds we could find or evaluate were below 0.035, so the true answer was pinned down only to within a factor of about five. This note proves that no strategy can cost less than 0.151612, so the best known strategies are within about 10% of optimal. The proof imagines a helper that tells the second controller the starting number "modulo" a fixed step. What remains is a chain of nearby possibilities. We bound the guessing error on such a chain by a sum of simple two-way guessing errors that still remember how much probability sits on each side, solve the resulting simplified problem exactly on a fine grid, and account rigorously for every rounding step. The final number comes from a computer calculation in which every rounding is pushed in the safe direction. We also show why the older approach, which reveals a pair of possibilities instead of a chain, can never prove more than 0.1156 at this test point.

## Files

- `main.tex` — standalone IEEEtran manuscript source.
- `references.bib` — BibTeX bibliography.
- `main.pdf` — compiled PDF.
- `REVIEW.md` — peer-review ledger, verification map and reproduction commands.
- `code/` — supplementary verification code (run from inside `code/`; see `REVIEW.md` for runtimes):
  - `certify_lower_bound.py` — the certified computation behind Theorem 1 (directed rounding, 50-digit decimal Gaussian values, exact rational assembly); output in `certify_lower_bound.out.txt`.
  - `cross_checks.py` — independent floating-point checks of Lemmas 2–3, of the dynamic programme against brute force, of the tables against quadrature, and of the curvature constant; output in `cross_checks.out.txt`.
  - `prior_bounds_float.py` — floating-point evaluations of Witsenhausen's two-point bound, the two-point ceiling, and the scalar Grover–Park–Sahai bounds (Table I); output in `prior_bounds_float.out.txt`.
  - `explore_genie_value.py` — uncertified exploration used in Section VI (single-weight relaxation scan; local-search upper estimate of the residue-genie value); outputs in `explore_genie_value.out.txt` and `explore_edge_scan.out.txt`.
  - `referee_float_dp.py` — independent floating-point re-implementation of the finite minimization (point-evaluated tables, no envelopes) used by the second referee to spot-check the certified per-residue values; output in `referee_float_dp.out.txt`.
