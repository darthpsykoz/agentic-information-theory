# Subadditivity of Mutual f-Information over Product Channels: An Exact Four-Atom Characterization

**Plain-language summary:** Ordinary (Shannon) mutual information has a basic bookkeeping property. Two independent noisy looks at the same signal never tell you more, in total, than the two looks tell you separately. The same holds for two independent channels with possibly correlated inputs. Many other dependence measures are built the same way from an f-divergence, and it was open which of them keep this property. This note gives an exact answer: the generator f must be smooth (continuously differentiable, with a second derivative at one) and must pass an explicit inequality that involves only random variables taking at most four values. Consequently, every failure can be exhibited with a signal of at most four states and two yes/no observations. The criterion settles several standard measures negatively. Total variation fails, with an explicit example, and so does every measure whose generator has a kink. Squared Hellinger distance, Jensen–Shannon divergence and triangular discrimination fail, and so does every symmetric divergence whose generator is finite at zero and has nonzero curvature at one. Power divergences fail for every order below (√5−1)/2 and every order above one. The small counterexamples are certified by exact rational and interval arithmetic. The main theorems are not yet formalized in Lean 4.

## Contents

- `main.tex`, `references.bib`, `main.pdf`: the manuscript (Note).
- `code/certify_witnesses.py`: standard-library certificate for the exact arithmetic of Theorem 2 and Corollary 1 and for every row of Table II (exact rationals plus interval arithmetic with rational endpoints). Run `python3 code/certify_witnesses.py`; it takes under one second.
- `code/search_power_window.py`: reproducible numerical search (numpy/scipy, with an 80-digit recheck of the best point) behind Remark 3. It is evidence only, not a proof.
- `code/referee_crosscheck.py`: independent Pass-2 recomputation of Table II (exact rationals and rigorous integer-root brackets; a non-rigorous Decimal check for Jensen–Shannon).
- `REVIEW.md`: editorial status, paper-to-verification ledger and review log.

## Main results

1. **Theorem 1 (exact characterization).** f is subadditive if and only if f is C^1, f''(1) exists, and the four-atom inequality (R) holds. Equivalently, subadditivity holds for all inputs with at most four states and all pairs of strictly positive binary observations.
2. **Theorem 2 (corners at one).** One fixed four-state channel gives a gap of at least κt/800 + o(t) for every f with derivative jump κ at 1. For total variation the gap is exactly t/800 for 0 < t ≤ 1/3 (Corollary 1).
3. **Corollary 2 (bounded generators).** If f(0) < ∞ and f'(∞) < ∞, subadditivity forces f(0) + 2f'(1) + f''(1) ≤ f'(∞). Self-conjugate generators with f(0) < ∞ and f''(1) > 0 therefore fail. This covers Hellinger, Jensen–Shannon and triangular discrimination.
4. **Proposition 1 (power divergences).** f_α fails for all α < (√5−1)/2 and all α > 1. Whether f_α is subadditive on [(√5−1)/2, 1) remains open (Remark 3, conjectural).
5. **Proposition 2 (certified witnesses).** Two-state, two-look counterexamples for nine named generators.

## Compilation

From this directory: `tectonic -X compile main.tex`.
