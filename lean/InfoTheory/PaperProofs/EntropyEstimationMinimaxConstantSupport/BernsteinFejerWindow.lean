import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The real Fejér window used to transfer the cosine gap to the finite degree moments. -/

open MeasureTheory Set
open Real

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The Fourier integral of the triangular window, with the manuscript's normalization. -/
noncomputable def bernsteinFejerWindow (x : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, (1-|v|)*cos (v*x)

private theorem bernstein_even_window {f : ℝ → ℝ} (hf : Continuous f)
    (he : Function.Even f) :
    (∫ v in (-1 : ℝ)..1, (1-|v|)*f v) = 2*(∫ v in (0 : ℝ)..1, (1-v)*f v) := by
  have hc : Continuous (fun v : ℝ => (1-|v|)*f v) := by fun_prop
  have hleft : (∫ v in (-1 : ℝ)..0, (1-|v|)*f v) =
      ∫ v in (0 : ℝ)..1, (1-|v|)*f v := by
    have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ => (1-|v|)*f v)
      (a := 0) (b := 1)
    simp only [abs_neg, show ∀ v, f (-v) = f v from he, neg_zero] at h
    exact h.symm
  have hright : (∫ v in (0 : ℝ)..1, (1-|v|)*f v) =
      ∫ v in (0 : ℝ)..1, (1-v)*f v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    change (1-|v|)*f v = (1-v)*f v
    rw [abs_of_nonneg hv.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hleft, hright]
  ring

private theorem bernstein_odd_window {f : ℝ → ℝ} (hf : Continuous f)
    (he : Function.Odd f) :
    (∫ v in (-1 : ℝ)..1, (1-|v|)*f v) = 0 := by
  have hc : Continuous (fun v : ℝ => (1-|v|)*f v) := by fun_prop
  have hleft : (∫ v in (-1 : ℝ)..0, (1-|v|)*f v) =
      -(∫ v in (0 : ℝ)..1, (1-|v|)*f v) := by
    have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ => (1-|v|)*f v)
      (a := 0) (b := 1)
    simp only [abs_neg, show ∀ v, f (-v) = -f v from he, mul_neg, intervalIntegral.integral_neg, neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hleft, neg_add_cancel]

private theorem bernstein_half_window_mass : (∫ v in (0 : ℝ)..1, 1-v) = 1/2 := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun v : ℝ => v) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Exact elementary formula for the continuous Fejér window, including the origin. -/
theorem bernsteinFejerWindow_eq (x : ℝ) :
    bernsteinFejerWindow x = if x = 0 then 1 else 2*(1-cos x)/x^2 := by
  unfold bernsteinFejerWindow
  rw [bernstein_even_window (by fun_prop) (by intro v; change cos ((-v)*x) = cos (v*x); rw [neg_mul,cos_neg])]
  split_ifs with hx
  · simp [hx, bernstein_half_window_mass]
  · have he : (∫ v in (0 : ℝ)..1, (1-v)*cos (v*x)) = (1-cos x)/x^2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ => (1-v)*sin (v*x)/x - cos (v*x)/x^2)
        (f' := fun v : ℝ => (1-v)*cos (v*x)) (a := 0) (b := 1)
      have hderiv (v : ℝ) : HasDerivAt
          (fun v : ℝ => (1-v)*sin (v*x)/x - cos (v*x)/x^2)
          ((1-v)*cos (v*x)) v := by
        have hv := (hasDerivAt_id v).mul_const x
        have hs := (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul hv.sin).div_const x
        have hc := hv.cos.div_const (x^2)
        convert hs.sub hc using 1
        · rfl
        · change (1-v)*cos (v*x) =
            ((0-1)*sin (v*x)+(1-v)*(cos (v*x)*(1*x)))/x - (-sin (v*x)*(1*x))/x^2
          field_simp
          ring
      rw [h (fun v _ => hderiv v) ((by fun_prop : Continuous (fun v : ℝ => (1-v)*cos (v*x))).intervalIntegrable _ _)]
      simp
      ring
    rw [he]
    ring

/-- The exact window is nonnegative and has supremum one. -/
theorem bernsteinFejerWindow_mem_Icc (x : ℝ) : bernsteinFejerWindow x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [bernsteinFejerWindow_eq]
    split_ifs
    · norm_num
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one x))) (sq_nonneg x)
  · unfold bernsteinFejerWindow
    rw [bernstein_even_window (by fun_prop) (by intro v; change cos ((-v)*x) = cos (v*x); rw [neg_mul,cos_neg])]
    have hm : (∫ v in (0 : ℝ)..1, (1-v)*cos (v*x)) ≤ (∫ v in (0 : ℝ)..1, 1-v) := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (by fun_prop : Continuous (fun v : ℝ => (1-v)*cos (v*x))).intervalIntegrable _ _
      · exact (by fun_prop : Continuous (fun v : ℝ => 1-v)).intervalIntegrable _ _
      · intro v hv
        exact mul_le_of_le_one_right (sub_nonneg.mpr hv.2) (cos_le_one _)
    rw [bernstein_half_window_mass] at hm
    linarith

/-- A modulation of the Fejér window corresponds exactly to a shifted triangular integral. -/
theorem bernsteinFejerWindow_cos_mul (k x : ℝ) :
    cos (k*x)*bernsteinFejerWindow x = ∫ v in (-1 : ℝ)..1, (1-|v|)*cos ((k+v)*x) := by
  have hf : Continuous (fun v : ℝ => (1-|v|)*cos (v*x)) := by fun_prop
  have hg : Continuous (fun v : ℝ => (1-|v|)*sin (v*x)) := by fun_prop
  have heq : (fun v : ℝ => (1-|v|)*cos ((k+v)*x)) =
      fun v => cos (k*x)*((1-|v|)*cos (v*x)) - sin (k*x)*((1-|v|)*sin (v*x)) := by
    funext v
    rw [add_mul, cos_add]
    ring
  rw [heq, intervalIntegral.integral_sub ((hf.const_mul _).intervalIntegrable _ _)
    ((hg.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    bernstein_odd_window (f := fun v => sin (v*x)) (by fun_prop)
      (by intro v; change sin ((-v)*x) = -sin (v*x); rw [neg_mul,sin_neg]),
    mul_zero, sub_zero, bernsteinFejerWindow]

run_cmd do
  for declaration in #[``bernsteinFejerWindow, ``bernsteinFejerWindow_eq,
      ``bernsteinFejerWindow_mem_Icc, ``bernsteinFejerWindow_cos_mul] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
