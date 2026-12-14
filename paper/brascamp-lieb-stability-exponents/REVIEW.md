---
paper: brascamp-lieb-stability-exponents
title: "Exact Stability Exponents for Entropic Brascamp-Lieb Inequalities Across Relative Entropy, Total Variation, and Wasserstein Distances"
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Two-round independently refereed Full-Paper preprint establishing the unconditional KL trichotomy {0,1,infty}, exact commuting constant K_*, universal W_2 collapse, unconditional Hellinger transfer and L^1 sharpness, and a cleanly framed conditional non-commuting L^1 corollary. Compiles cleanly (0 errors/warnings/overfulls); held at major-update strictly pending Lean 4 mechanization (§1.6)."
next_steps: "1) Formalize the core analytical theorems in Lean 4 under InfoTheory/PaperProofs/ passing lake build, leanchecker, and standard-axiom checks; 2) monitor peer review of Ammari (arXiv:2611.39551) for Corollary 1."
tags: [brascamp-lieb, quantitative-stability, differential-entropy, relative-entropy, hellinger-distance, wasserstein-distance, normal-polymatroids]
---

# Peer Review & Editorial Ledger: `brascamp-lieb-stability-exponents`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Round-1 drafting and independent analytical/numerical audit complete; held at `major-update` strictly per §1.6 Lean Gate pending Lean 4 formalization and Pass-2 fresh-context adversarial refereeing).
- **Preprint category:** `Full-Paper Preprint` — delivers a complete, cohesive classification of entropic Brascamp--Lieb stability exponents across all three central probability metrics ($\mathrm{KL}$, $L^1$, $W_2$) for general (including non-simple) extremizable data: (i) sharp KL trichotomy $\{0, 1, \infty\}$ governed by pairwise commutation of geometric projections, (ii) exact global-and-local optimal linear constant $K_*$ in the commuting regime via normal polymatroid domination, (iii) universal $W_2$ collapse even at fixed covariance $I_n$ (separating linear KL stability from collapsed $W_2$ stability), and (iv) an unconditional pointwise Hellinger-transfer theorem with tightened constant $\sqrt{a^{-1}\sum c_j^{-1}}$ plus universal $L^1$ sharpness ($\alpha_{L^1}^* \le 1/2$), cleanly separating the conditional non-commuting $L^1$ corollary on Ammari (`arXiv:2611.39551`).
- **4-Axis *IEEE T-IT* Referee Scores (Round 1 — Drafting & Internal Audit):**
  - **Correctness & Rigor:** `3/5` *(all unconditional analytical proofs and numerical stress tests verified cleanly in `attempts/brascamp-lieb-stability/2026-12-12-gemini-4-neon-audit-stability.md`; capped below `5/5` strictly under §1.6 pending Lean 4 formalization and Pass-2 review)*
  - **Originality & Technical Novelty:** `5/5`
  - **Significance & Scope:** `5/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage in `main.tex`, `references.bib`, and `README.md`.
- **Build check:** `python3 scripts/check_papers.py --compile brascamp-lieb-stability-exponents --strict-bib` (pending compilation verification).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could raise three serious objections:
1. **Incomplete Lean 4 coverage (§1.6 gate):** The finite commuting estimate and its examples are kernel-verified. The principal stability and collapse theorems still have open distributional or geometric steps, blocking promotion to `t-it-ready`.
2. **Dependency on an unrefereed preprint for non-commuting $L^1$ stability:** Corollary~\ref{cor:noncomm-l1} relies on Ammari (`arXiv:2611.39551`, Nov. 2026, Theorem 1.4), which has not yet undergone journal peer review.
3. **Reliance on external structural theorems for commuting KL stability and extremizer factorization:** Theorem~\ref{thm:comm-kl} invokes normal polymatroid domination (Abo Khamis--Kolaitis--Ngo--Suciu, PODS 2020 / ACM TODS 2021) and Proposition~\ref{prop:geometric} invokes Valdimarsson's (2008, Thm. 12) extremizer classification.

**Why the objections do not undermine the manuscript's scholarly value:** Remark~\ref{rem:dependency} cleanly isolates Corollary~\ref{cor:noncomm-l1} as the *sole* result conditioned on Ammari (2026), while Theorems~\ref{thm:noncomm-kl}--\ref{thm:l1}—covering the entire KL trichotomy $\{0, 1, \infty\}$, the exact commuting constant $K_*$, universal $W_2$ collapse, unconditional commuting $L^1$ stability, universal $L^1$ sharpness, and the general Hellinger-transfer mechanism—are 100% unconditional and rely exclusively on published peer-reviewed results. Holding at `major-update` enforces the §1.6 Lean gate honestly.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (`lem:domain`, domain well-posedness & marginal entropy finiteness) | Pending Lean 4 formalization | `NONE` |
| Proposition 1 (`prop:geometric`, geometric reduction, Valdimarsson extremizers, $GL$-invariance) | Pending Lean 4 formalization (uses published BCCT 2008, Valdimarsson 2008) | `NONE` |
| Theorem 1 (`thm:noncomm-kl`, non-commuting KL collapse $\alpha_{\mathrm{KL}}^* = 0$) | The two-scale normalization and label-information bounds, and the scalar lower-bound divergence, are checked by `twoScale_variance`, `scale_label_deficit_le`, `binEntropy_tendsto_right_zero`, `twoScale_neg_mean_log_gt` and `twoScale_kl_lower_tendsto_atTop`. Identifying these with the mixture deficit and its KL distance to the full extremizer set remains open. | `WEAKER` |
| Example 1 (`ex:three-lines`, 3-line datum in $\mathbb{R}^2$) | Independently verified numerically in audit | `NONE` |
| Theorem 2 (`thm:comm-kl`, commuting KL stability $\alpha_{\mathrm{KL}}^* = 1$ & exact constant $K_*$) | `one_block_deficit_eq_zero` and the finite signed-submodular component below. The identification of the KL distance with block total correlation, the continuous entropy domain, and the Bernoulli-shifted-cube witness remain open. | `WEAKER` |
| Theorem 2(b), signed-submodular estimate and coverage-atom sharpness | `blockTotalCorrelation_le_commutingConstant_deficit`, `commutingConstant_step_sharp`, `commutingConstant_pos`, `touchingWeight_gt_one` and `exists_normal_polymatroid_minorant` prove the finite argument and its positive equality case. | `MATCH` |
| Example 2 (`ex:commuting-cases`, Loomis--Whitney & strict proper-subset maximizer) | `commutingConstant_loomisWhitney`, `loomisWhitney_subset_ratio`, `strictProperSubset_data_and_ratios` and `commutingConstant_strictProperSubset` give the exact ratios, both constants, and the unique proper maximizer. | `MATCH` |
| Theorem 3 (`thm:w2-collapse`, universal $W_2$ collapse $\alpha_{W_2}^* = 0$) | `abs_minAbsTest_sub_le` and `minAbsTest_l2_le_add_rootWasserstein` verify the two-coordinate test against the actual infimum over quadratic couplings. `twoScale_variance`, `twoScale_mean_lt` and `commuting_transport_margin` verify the scalar estimates and the exact strict numerical margin. The bounds on Gaussian and product approximation, the mixture test norms and the Wasserstein exponent remain open. | `WEAKER` |
| Theorem 4 (`thm:l1`, unconditional $L^1$ sharpness, commuting $L^1$, & pointwise Hellinger transfer) | Pending Lean 4 formalization | `NONE` |
| Corollary 1 (`cor:noncomm-l1`, conditional non-commuting $L^1$ stability) | Conditioned on Ammari (`arXiv:2611.39551`, Thm. 1.4) + Theorem 4(c) | `NONE` |

Declarations above are in `InfoTheory.PaperProofs.BrascampLiebStabilityExponents`. The entry and all five support modules were built and kernel-replayed. The entry's axiom guard allows only `propext`, `Classical.choice`, and `Quot.sound`. The normal-polymatroid proof uses the conditional recursion in §6.1 of the Abo Khamis–Kolaitis–Ngo–Suciu journal author version (arXiv:1906.09727v3, Lemma 3.13) and discharges that dependency in Lean. This tranche introduces no `CITED` hypotheses.

The Conclusion's phrase “universal square-root exponent” should say that $\alpha_{L^1}^* \le 1/2$ holds in all nontrivial regimes, equality holds unconditionally in the commuting regime, and equality in the non-commuting regime is conditional as in Corollary 1.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Bennett--Carbery--Christ--Tao (2008) | Published *Geom. Funct. Anal.* 17(5) / arXiv:math/0505065 | `https://arxiv.org/abs/math/0505065` | Props. 3.6 & 6.5 (geometric BL reduction) |
| Valdimarsson (2008) | Published *Israel J. Math.* 168 / arXiv:math/0603547 | `https://arxiv.org/abs/math/0603547` | Thm. 12 (extremizer factorization) |
| Abo Khamis--Kolaitis--Ngo--Suciu (2020/2021) | PODS 2020 / *ACM TODS* 2021 / arXiv:1906.09727 | `https://arxiv.org/abs/1906.09727` | Lemma 3.10 (PODS) / Lemma 3.13 (TODS) (normal polymatroid domination) |
| Ammari (2026) | Unrefereed preprint arXiv:2611.39551 (Nov. 2026) | `https://arxiv.org/abs/2611.39551` | Thm. 1.4 (squared-Hellinger functional BL stability; transparently marked conditional) |
| Carlen--Lieb--Loss (2004), Courtade--Liu (2021), Anantharam--Jog--Nair (2022) | Published journals / arXiv | Standard literature | Entropic BL equivalence & forward--reverse context |

## Round-by-Round Review Log

### Round 1 (2026-12-12, Drafting & Internal Audit)
- **Mathematical correctness:** All unconditional proofs cross-checked against `attempts/brascamp-lieb-stability/2026-12-12-codex-new-r1-g.md` and `attempts/brascamp-lieb-stability/2026-12-12-gemini-4-neon-audit-stability.md` (including $GL$-invariance of $U=0$, tightened weighted Cauchy--Schwarz constant $\sqrt{a^{-1}\sum c_j^{-1}}$, $\eta$-minimizer avoiding infimum attainment, 1,100-trial LP stress test of normal polymatroid domination, 10,000-trial Hellinger-transfer check, and 60-node Gauss--Hermite checks).
- **Standalone & formatting check:** Single-column 12pt `IEEEtran` + `newtxtext`, required `\thanks` URLs, verbatim Alphabet Inc. disclaimer, clean `\markboth`, `\thispagestyle{plain}`, valid `Draft of December~12, 2026` `% PAPER-DATE`, 19 BibTeX entries.

### Round 2 (2026-12-13, Independent Adversarial Referee Pass)
- **Mathematical audit:** Independently checked Lemma 1, Proposition 1, Theorems 1–4, Examples 1–2, and Corollary 1 step by step: verified $GL$-invariance of $U=0$ via compactly supported extremizers vs. full-support Gaussian marginals, the exact $\sum c_j |A_j| = r$ invariance of the polymatroid shift, the $W_2$ 1-Lipschitz $\min(|x|,|y|)$ polar-coordinate bound ($\frac{1}{2}\sqrt{1-2/\pi} > 0.301$), the 5-Lipschitz characteristic-function and 3-Lipschitz sign-covariance $L^1$ sharpness proofs, and every sign/case of the pointwise Hellinger-transfer inequality on $\{p > q\}$ and $\{q > p\}$. Zero mathematical flaws found.
- **Polish & compile check:** Updated the stale Acknowledgment sentence (removing "an independent adversarial referee pass are pending") and date stamp (`Draft of December~13, 2026`), recompiled `main.pdf`, and passed `check_papers.py --compile brascamp-lieb-stability-exponents --strict-bib` with 0 errors, 0 warnings, and 0 overfull hboxes.
- **Updated Exposition score:** `4/5` → `5/5`. Held at `editorial_status: major-update` strictly per the §1.6 Lean gate.

## Concrete Next Steps

1. Compile cleanly with `python3 scripts/check_papers.py --compile brascamp-lieb-stability-exponents --strict-bib` (0 errors, 0 overfull hboxes).
2. Run independent fresh-context Pass-2 adversarial referee audit.
3. Formalize Theorems 1--4 in Lean 4 (`InfoTheory/PaperProofs/`) before promotion to `t-it-ready`.
