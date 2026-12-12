import Mathlib

/-!
# Finite part of the scaled top-merge certificate for chains E and E'

Attempt file:
`attempts/less-noisy-bc-four-receivers/2026-12-12-claude-opus-5-5-scaled-top-merge.md`.

For binary-input symmetric receivers, `λ₂ J₂ - λ₁ J₁` is concave on the input simplex iff
`λ₂ φ₂(w) ≥ λ₁ φ₁(w)` for all `w ∈ [0,1)` (curvature comparison, van Dijk's criterion).
For `Y₁ = EBSC(e,r)` and `Y₂ = BEC(e)`:
`φ₂(w) = (1-e)/(1-w)` and `φ₁(w) = (1-e)/(1-w) + e c/(1-c w)` with `c = (1-2r)²`.
With `λ₁ = 1`, `λ₂ = 1 + t`, the comparison reads `t (1-e)/(1-w) ≥ e c/(1-c w)`.

This file proves:
* `scaled_domination_iff`: for `0 ≤ e < 1`, `0 ≤ c ≤ 1`, the comparison holds for every
  `w ∈ [0,1)` iff `e c ≤ t (1-e)`;
* the exact thresholds `κ = 1 + e c/(1-e)` for chains E (`124/117`) and E' (`5641/5625`).

The converse (Theorem A of the attempt file) that turns this comparison into
`h_C(λ) = h_S(λ)` is proved on paper only.
-/

namespace InfoTheory.PaperProofs.LessNoisyFourScaledTop

/-- Pointwise scaled curvature comparison for EBSC(e,r) over BEC(e). -/
theorem scaled_domination_of_le {e c t w : ℝ} (he0 : 0 ≤ e) (_he1 : e < 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hw0 : 0 ≤ w) (hw1 : w < 1) (h : e * c ≤ t * (1 - e)) :
    e * c / (1 - c * w) ≤ t * (1 - e) / (1 - w) := by
  have h1w : 0 < 1 - w := by linarith
  have hcw : 0 < 1 - c * w := by nlinarith
  rw [div_le_div_iff₀ hcw h1w]
  have hec : 0 ≤ e * c := mul_nonneg he0 hc0
  have ht : 0 ≤ t * (1 - e) := le_trans hec h
  -- e c (1-w) ≤ e c (1 - c w) ≤ t(1-e)(1 - c w)
  have hA : e * c * (1 - w) ≤ e * c * (1 - c * w) := by
    apply mul_le_mul_of_nonneg_left _ hec; nlinarith
  have hB : e * c * (1 - c * w) ≤ t * (1 - e) * (1 - c * w) :=
    mul_le_mul_of_nonneg_right h hcw.le
  linarith

/-- The comparison on all of `[0,1)` is equivalent to the condition at `w = 0`. -/
theorem scaled_domination_iff {e c t : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) :
    (∀ w : ℝ, 0 ≤ w → w < 1 → e * c / (1 - c * w) ≤ t * (1 - e) / (1 - w)) ↔
      e * c ≤ t * (1 - e) := by
  constructor
  · intro H
    have := H 0 le_rfl (by norm_num)
    simpa using this
  · intro h w hw0 hw1
    exact scaled_domination_of_le he0 he1 hc0 hc1 hw0 hw1 h

/-- Threshold `κ = 1 + e c/(1-e)` for chain E: `e = 7/20`, `r = 1/3`, `c = 1/9`. -/
theorem kappa_E : (1 : ℝ) + (7/20) * (1 - 2 * (1/3 : ℝ))^2 / (1 - 7/20) = 124/117 := by
  norm_num

/-- Threshold for chain E': `e = 16/25`, `r = 12/25`, `c = 1/625`. -/
theorem kappa_E2 : (1 : ℝ) + (16/25) * (1 - 2 * (12/25 : ℝ))^2 / (1 - 16/25) = 5641/5625 := by
  norm_num

/-- Chain E: every `λ₂/λ₁ = 1 + t` with `t ≥ 7/117` satisfies the comparison on `[0,1)`. -/
theorem certified_E {t : ℝ} (ht : 7/117 ≤ t) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (7/20 : ℝ) * (1/9) / (1 - (1/9) * w) ≤ t * (1 - 7/20) / (1 - w) :=
  scaled_domination_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw0 hw1
    (by nlinarith)

/-- Chain E': every `λ₂/λ₁ = 1 + t` with `t ≥ 16/5625` satisfies the comparison on `[0,1)`. -/
theorem certified_E2 {t : ℝ} (ht : 16/5625 ≤ t) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (16/25 : ℝ) * (1/625) / (1 - (1/625) * w) ≤ t * (1 - 16/25) / (1 - w) :=
  scaled_domination_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw0 hw1
    (by nlinarith)

run_cmd do
  for result in #[``InfoTheory.PaperProofs.LessNoisyFourScaledTop.scaled_domination_of_le,
      ``InfoTheory.PaperProofs.LessNoisyFourScaledTop.scaled_domination_iff,
      ``InfoTheory.PaperProofs.LessNoisyFourScaledTop.kappa_E,
      ``InfoTheory.PaperProofs.LessNoisyFourScaledTop.kappa_E2,
      ``InfoTheory.PaperProofs.LessNoisyFourScaledTop.certified_E,
      ``InfoTheory.PaperProofs.LessNoisyFourScaledTop.certified_E2] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LessNoisyFourScaledTop
