import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory Real Set

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The common sixth-power envelope has finite mass and second moment. -/
theorem inverseEnvelope_integrable :
    Integrable (fun r : ℝ => (1+r^2)*(if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)) volume := by
  have hm : Measurable (fun r : ℝ => (1+r^2)*(if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)) := by
    apply ((continuous_const.add (continuous_id.pow 2)).measurable).mul
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const (((continuous_abs.measurable).inv).pow_const 6)
  apply (integrable_inv_one_add_sq.const_mul 4).mono' hm.aestronglyMeasurable
  filter_upwards with r
  have hp : 0 < 1+r^2 := by positivity
  have hnon : 0 ≤ (1+r^2)*(if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6) := by positivity
  rw [Real.norm_of_nonneg hnon]
  by_cases h : |r| ≤ 1
  · simp only [if_pos h, mul_one]
    have hs : r^2 ≤ 1 := by nlinarith [sq_abs r, mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg r) zero_le_one)]
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    nlinarith [sq_nonneg (r^2-1)]
  · have ha : 1 ≤ |r| := le_of_lt (lt_of_not_ge h)
    have hs : 1 ≤ r^2 := by nlinarith [sq_abs r]
    have h2 : r^2 ≤ (r^2)^2 := by nlinarith [sq_nonneg (r^2-1)]
    have h3 : (r^2)^2 ≤ (r^2)^3 := by nlinarith [mul_nonneg (sq_nonneg (r^2)) (sub_nonneg.mpr hs)]
    have hr : 0 < |r|^6 := pow_pos (lt_of_lt_of_le zero_lt_one ha) _
    simp only [if_neg h, inv_pow]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hr hp]
    rw [← sq_abs r] at hs h2 h3
    rw [← sq_abs r]
    nlinarith [sq_nonneg (|r|^2-1)]

run_cmd do
  for declaration in #[``inverseEnvelope_integrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
