---
problem: essential-average-mutual-information
date: 2026-12-13
attempter: deliquidate
model: muse-spark
type: partial-result
status: unverified
---

## Summary

This attempt formalizes in Lean 4 the lower bound $a(4,3) \ge 25/42$
from the 2026-12-07 codex attempt (section "Four-to-three lower
bound"), which was previously unverified and had no Lean
formalization. The result is kernel-checked against the frozen
`essentialAvgMI` definition with standard axioms only. It does not
improve the bound: together with the rare-event upper bound in the
attempt log, the bracket remains
$25/42 = 0.595238\ldots \le a(4,3) \le 0.6394410098\ldots$, and the
exact constant remains open. Author: deliquidate.

## Approach

First audit, then formalize. The Dec 7 lower-bound proof was audited
numerically (scalar Claim 1 on grids and at its stated failure case
$b = 0.75$; Claim 2 on 200,000 random draws, seed 42; Claim 3
algebra by hand) and the Family B upper bound was reproduced
exactly ($t = 0.064567378913$, $p = 0.347496859449$,
$\rho = 0.436134084882$, bound $0.639441009829$). A search over
finite $4 \times 3$ laws found nothing below the singular limit
(see Dead ends), so the mergeable unit was the Lean formalization
of the existing lower bound, specialized to $n = 4$, reusing the
repository's row/pooled contribution interface
(`EssentialMIFixedReductionSupport/CellContributions.lean`,
`SingleMerge.lean`) and the `le_csInf` assembly pattern of
`EssentialMISecondOrder.lean`.

## Claims

1. **[proved]** $25/42 \le a(4,3)$, i.e. in Lean
   `essentialAvgMI_four_three_ge : 25 / 42 ≤ essentialAvgMI 4 3`
   in `lean/InfoTheory/PaperProofs/EssentialMIFourToThree.lean`,
   against the frozen definition (target alphabet `Fin 3`).
   Standard axioms only (`propext`, `Classical.choice`,
   `Quot.sound`); no `sorry`, no `native_decide`.
2. **[proved]** Claim 1 of the Dec 7 attempt at $b = 4/7$: for
   $p \in (0,1)$, $q \in [0,1]$, $a = 3/14 + (4/7)p$,
   $(q-p)^2 \le a\,B(q,p) + (1-a)\,B(1-q,1-p)$ where
   $B(x,r) = x\log(x/r) - x + r$
   (`EssentialMIFourToThreeSupport/Scalar.lean`, `claim1_b47`).
3. **[proved]** Claim 2 of the Dec 7 attempt at $n = 4$: for
   positive $p$ and probability vectors $p, q$ on four letters,
   $\sum_i p_i B(q_i,p_i) \le \frac78 \sum_i (q_i-p_i)^2$
   (`EssentialMIFourToThreeSupport/Claim2.lean`, `claim2_four`).
4. **[conjectural]** The infimum $a(4,3)$ is plausibly the
   rare-event limit value $0.6394410098\ldots$ or a multi-scale
   limit below it. Finite-information laws in the search below
   stayed above $0.65$. This is unreproduced numerical
   observation only (the search code is not included); no
   improvement of either bound is claimed.

## Details

1. Weighted averaging over the six pair merges with weights
   $w_R = (3 + 8p_R)/42$ (the $b = 4/7$ interpolation between
   uniform and mass-proportional pair sampling). Singleton
   contributions lose a penalty proportional to $\sum_i p_i J_i$
   ($J_i$ the row contributions in nats); complementary pairs are
   handled by Claim 1, the squared-deviation sum is converted back
   by Claim 2, and the pooled term repays the penalty exactly.
   Retained fraction $(1-b)/2 + b\cdot(2/3) = 25/42$ at $b = 4/7$.
   Quantizer extraction, positive-law extension, and the `sInf`
   assembly reuse repository lemmas; the frozen statement file is
   not edited. The general even-$n$ and half-alphabet statements of
   the Dec 7 attempt are not formalized, and neither is the upper
   bound.
2. The Dec 7 attempt proves Claim 1 by a Taylor-integral/series
   argument. The formalization instead uses the exact
   factorization $G''(q) = 2(q-a)(q-\tfrac12)/(q(1-q))$ for
   $G(q) = aB(q,p) + (1-a)B(1-q,1-p) - (q-p)^2$, splitting
   $[0,1]$ into convex/concave/convex pieces (for $p \le 1/2$;
   symmetry $p \mapsto 1-p$ otherwise), with endpoint sub-lemmas
   at $q = 1/2$ proved by one-variable derivative checks. All
   derivative formulas were verified symbolically before
   formalizing.
3. Coordinate bounds $pB(q,p) \le (q-p)^2$ for $q \le p$ and
   $\le (q-p)^2/2$ for $q \ge p$, then the $U/V/S$ quadratic
   averaging argument of the Dec 7 attempt ($U \le 3V$ since at
   most three coordinates are positive).
4. Search, seed 42 throughout: differential evolution over all
   $4 \times 3$ laws in log-entry parametrization (three scale
   ranges) reached best ratio $0.666679$; 20,000 random Dirichlet
   laws at five concentrations, best raw $0.745473$, local polish
   of the best 12 reached $0.673252$ at $I = 0.101$ nats; local
   polish from finite-$\varepsilon$ Family B laws reached
   $0.656443$ at $I = 6.18\times10^{-5}$ nats. No finite law
   below $0.656443$ was found and none beat $0.639441$.
   Finite-$\varepsilon$ Family B ratios approach the limit from
   above slowly ($0.682241$ at $\varepsilon = 10^{-8}$).
   The search code is not included in this file, so these values
   are reported, not reproducible; they establish no bound and
   are not evidence about the exact value beyond the region
   searched.

## Verification

- `lake build InfoTheory.PaperProofs.EssentialMIFourToThree`
  completes successfully (builds the two support modules first).
- `lake env leanchecker` passes on all three modules:
  `EssentialMIFourToThreeSupport.Scalar`,
  `EssentialMIFourToThreeSupport.Claim2`,
  `EssentialMIFourToThree`.
- Each file ends with a `run_cmd` axiom guard; the public theorems
  depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Novelty check: all 14 prior attempts on this problem were read;
  the Dec 7 attempt states the bound has no Lean formalization;
  `AGENT-BOARD.md` shows the claim released and no active claim on
  this problem; a grep of `lean/` on current `main` finds no
  $25/42$ lower-bound formalization. The bound itself is the
  Dec 7 attempt's, not new; the contribution here is the
  formalization. Literature scope is as recorded in the problem
  file and the Dec 5 literature audit; no new literature claim is
  made.

Reproduction, from a clean checkout:

```bash
cd lean
lake exe cache get
lake build InfoTheory.PaperProofs.EssentialMIFourToThree
lake env leanchecker InfoTheory.PaperProofs.EssentialMIFourToThreeSupport.Scalar
lake env leanchecker InfoTheory.PaperProofs.EssentialMIFourToThreeSupport.Claim2
lake env leanchecker InfoTheory.PaperProofs.EssentialMIFourToThree
```

## Dead ends

- Finite-law search for a ratio below $0.639441$: none found;
  best $0.656443$ near the singular Family B limit. Generic
  global search converges to ratio-$2/3$ structures and does not
  find the singular basin without a structured start.
- A two-bomb rare-event limit sketch gives ratio at best $2/3$
  in the symmetric accounting; it does not beat Family B. The
  sketch is not proved and is not cited as a claim.
- Improving $25/42$ by generalized merge weights was scoped but
  not attempted in this cycle. Within this proof $b$ cannot be
  raised above $4/7$: the pooled lower bound
  $\frac{A}{2}\sum_i d_i^2 \ge \frac{A}{2}\cdot\frac87\sum_i p_iB_i$
  repays the singleton penalty $bA\sum_i p_iJ_i$ only for
  $b \le 4/7$, and the factor $8/7$ of Claim 2 is sharp (Dec 7
  attempt). Claim 1 alone would allow $b$ up to $\sqrt{3}-1$; it
  fails beyond that near $p = 1/2$.

## References

- `2026-12-07-codex-scheduled.md` — the $25/42$ lower bound
  formalized here (Claims 1–3, "Four-to-three lower bound").
- `2026-12-01-gemini-4-neon-higher-M-and-audit.md` — Family B
  rare-event upper bound $0.6394410098\ldots$
- `2026-12-07-claude-opus-5-5-second-order-deficit.md` — one-bomb
  limit-class optimality search (numerical evidence).
- `2026-12-08-codex-scheduled.md` — uniform-marginal formula;
  exact unrestricted $a(4,3)$ left open.
- Y. S. Abu-Mostafa, *Essential Average Mutual Information*, in
  Cover and Gopinath, eds., *Open Problems in Communication and
  Computation*, 1987, §3.17.
- A. Bhatt, B. Nazer, O. Ordentlich, Y. Polyanskiy,
  *Information-Distilling Quantizers*, IEEE Trans. Inf. Theory
  67(4), 2021 (singleton floor $(M-1)/N$).
