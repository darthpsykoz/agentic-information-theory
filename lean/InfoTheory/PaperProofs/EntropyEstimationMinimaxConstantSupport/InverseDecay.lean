import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! Appendix B. Decay of the inverse cosine transform of the error between
a smooth target spectrum and a polynomial piece, before extension by zero. -/

open Real Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The positive-frequency integral for an even spectrum on two reflected bands. -/
noncomputable def bandInverse (l u : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ s in l..u, f s * cos (s * r)) / π

theorem bandInverse_continuous (l u : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (bandInverse l u f) := by
  unfold bandInverse
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun v : ℝ × ℝ => f v.2 * cos (v.2 * v.1))
  exact (hf.comp continuous_snd).mul (by fun_prop)

/-- One integration by parts. Retaining the frequency on the left also covers zero. -/
private theorem band_step {l u r : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (he : iteratedDeriv j f l = 0 ∧ iteratedDeriv j f u = 0)
    (v w : ℝ → ℝ) (hw : Continuous w) (hd : ∀ s, HasDerivAt v (w s * r) s) :
    |∫ s in l..u, iteratedDeriv j f s * w s| * |r| =
      |∫ s in l..u, iteratedDeriv (j+1) f s * v s| := by
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hder (s : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f s) s := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j) s).hasDerivAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := iteratedDeriv j f) (v := v) (u' := iteratedDeriv (j+1) f)
    (v' := fun s => w s * r) (a := l) (b := u)
    (hf.continuous_iteratedDeriv j (by simp)).continuousOn hv.continuousOn
    (fun s _ => hder s) (fun s _ => hd s)
    ((hf.continuous_iteratedDeriv (j+1) (by simp)).intervalIntegrable _ _)
    ((hw.mul continuous_const).intervalIntegrable _ _)
  simp only [he.1, he.2, zero_mul, sub_self, zero_sub, ← mul_assoc,
    intervalIntegral.integral_mul_const] at h
  rw [← abs_mul, h, abs_neg]

/-- The uniform error on the band bounds the inverse near zero. Six endpoint
cancellations give an additional factor of the inverse sixth power in the tails. -/
theorem bandInverse_decay {l u : ℝ} (hlu : l ≤ u) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (he : ∀ j : ℕ, j < 6 → iteratedDeriv j f l = 0 ∧ iteratedDeriv j f u = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ j : ℕ, j ≤ 6 → ∀ x ∈ Icc l u, |iteratedDeriv j f x| ≤ ε) (r : ℝ) :
    |bandInverse l u f r| ≤ (u-l)*ε/π * (if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6) := by
  let C (j : ℕ) := |∫ s in l..u, iteratedDeriv j f s * cos (s * r)|
  have hC (j : ℕ) (hj : j ≤ 6) : C j ≤ (u-l)*ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := u) (C := ε) (f := fun s => iteratedDeriv j f s * cos (s * r))
      (fun s hs => by
        rw [uIoc_of_le hlu] at hs
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hb j hj s (Ioc_subset_Icc_self hs)) (abs_cos_le_one _)
          (abs_nonneg _) hε.le).trans_eq (mul_one ε))
    simpa only [C, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlu), mul_comm ε] using h
  have h0 : |bandInverse l u f r| = C 0 / π := by
    rw [bandInverse, abs_div, abs_of_pos pi_pos]
    simp only [C, iteratedDeriv_zero]
  rw [h0]
  split_ifs with hr
  · rw [mul_one]
    exact div_le_div_of_nonneg_right (hC 0 (by decide)) pi_pos.le
  have hpair (j : ℕ) (hj : j+1 < 6) : C j * |r| ^ 2 = C (j+2) := by
    have h₁ := band_step (r := r) hf j (he j (by omega))
      (fun s => sin (s * r)) (fun s => cos (s * r)) (by fun_prop)
      (fun s => by simpa using ((hasDerivAt_id s).mul_const r).sin)
    have h₂ := band_step (r := r) hf (j+1) (he _ hj)
      (fun s => cos (s * r)) (fun s => -sin (s * r)) (by fun_prop)
      (fun s => by simpa using ((hasDerivAt_id s).mul_const r).cos)
    simp only [mul_neg, intervalIntegral.integral_neg, abs_neg] at h₂
    unfold C
    rw [sq, ← mul_assoc, h₁, h₂]
  have h6 : C 0 * |r| ^ 6 = C 6 := by
    rw [show C 0 * |r| ^ 6 = C 0 * |r| ^ 2 * |r| ^ 2 * |r| ^ 2 by ring,
      hpair 0 (by decide), hpair 2 (by decide), hpair 4 (by decide)]
  have hrpos : 0 < |r| := zero_lt_one.trans (lt_of_not_ge hr)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hrpos 6), div_mul_eq_mul_div, h6]
  exact div_le_div_of_nonneg_right (hC 6 le_rfl) pi_pos.le

run_cmd do
  for declaration in #[``bandInverse, ``bandInverse_continuous, ``band_step, ``bandInverse_decay] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
