import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The three actual sample-size trajectories printed in the entropy corollary. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The degree-`3/2` sample trajectory in Corollary 1. -/
noncomputable def entropyScalingPolynomialSamples (S : ℕ) : ℕ := ⌊(S : ℝ)^(3/2 : ℝ)⌋₊

/-- The nearly quadratic sample trajectory in Corollary 1. -/
noncomputable def entropyScalingNearlyQuadraticSamples (S : ℕ) : ℕ :=
  ⌊(S : ℝ)^2/Real.log (S : ℝ)^5⌋₊

private theorem entropyNatFloor_ratio_tendsto_one (F : ℕ → ℝ) (hF : Tendsto F atTop atTop) :
    Tendsto (fun i => (⌊F i⌋₊ : ℝ)/F i) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hF)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hF.eventually_gt_atTop 0] with i hi
    have h := Nat.lt_floor_add_one (F i)
    apply (le_div_iff₀ hi).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hi.ne']
    linarith
  · filter_upwards [hF.eventually_gt_atTop 0] with i hi
    exact (div_le_one hi).mpr (Nat.floor_le hi.le)

private theorem entropyScalingFloor_limits (F : ℕ → ℝ) {α : ℝ}
    (hF : Tendsto F atTop atTop)
    (hsmall : Tendsto (fun i : ℕ => F i*Real.log i^4/(i : ℝ)^2) atTop (𝓝 0))
    (hbudget : Tendsto (fun i : ℕ => F i*Real.log i/i) atTop atTop)
    (hphase : Tendsto (fun i : ℕ => Real.log (F i)/Real.log i) atTop (𝓝 α)) :
    let n (i : ℕ) := ⌊F i⌋₊
    Tendsto n atTop atTop ∧
      Tendsto (fun i : ℕ => (n i : ℝ)*Real.log i^4/(i : ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ => (n i : ℝ)*Real.log i/i) atTop atTop ∧
      Tendsto (fun i : ℕ => Real.log (n i)/Real.log i) atTop (𝓝 α) := by
  intro n
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hF
  have hratio := entropyNatFloor_ratio_tendsto_one F hF
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨hn,?_,?_,?_⟩
  · have h := hratio.mul hsmall
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hF.eventually_gt_atTop 0] with i hi
    change ((n i : ℝ)/F i)*(F i*Real.log i^4/(i : ℝ)^2) = _
    field_simp [hi.ne']
  · apply (hratio.pos_mul_atTop one_pos hbudget).congr'
    filter_upwards [hF.eventually_gt_atTop 0] with i hi
    change ((n i : ℝ)/F i)*(F i*Real.log i/i) = _
    field_simp [hi.ne']
  · have hδ := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_atTop hlog
    have hl := hphase.add hδ
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards [hF.eventually_gt_atTop 0,hn.eventually_gt_atTop 0] with i hi hni
    have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
    change Real.log (F i)/Real.log i+Real.log ((n i : ℝ)/F i)/Real.log i = _
    rw [Real.log_div hn0.ne' hi.ne']
    ring

private theorem entropyScalingPower_div_log_tendsto_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun i : ℕ => (i : ℝ)^a/Real.log i^k) atTop atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop (k : ℝ) a ha).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with i hi
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (zero_lt_one.trans hi)
  change Real.exp (a*Real.log i)/(Real.log i)^(k : ℝ) = _
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hi0, mul_comm a]

private theorem entropyScalingLog_div_power_tendsto_zero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun i : ℕ => Real.log i^k/(i : ℝ)^a) atTop (𝓝 0) := by
  have h := (entropyScalingPower_div_log_tendsto_atTop ha k).inv_tendsto_atTop
  exact h.congr fun i => inv_div _ _

/-- The linear trajectory is in the diverging-budget bias-dominated regime with phase one. -/
theorem entropyScalingLinear_limits :
    Tendsto (fun i : ℕ => (i : ℝ)*Real.log i^4/(i : ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ => (i : ℝ)*Real.log i/i) atTop atTop ∧
      Tendsto (fun i : ℕ => Real.log i/Real.log i) atTop (𝓝 1) := by
  have hS := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := Real.tendsto_log_atTop.comp hS
  refine ⟨?_,?_,?_⟩
  · apply (entropyScalingLog_div_power_tendsto_zero (show 0 < (1 : ℝ) by norm_num) 4).congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    rw [Real.rpow_one]
    field_simp [hi.ne']
  · apply hL.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    change Real.log i = _
    field_simp [hi.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    exact (div_self (Real.log_pos hi).ne').symm

/-- The `⌊S^(3/2)⌋` trajectory in Corollary 1, with phase `3/2`. -/
theorem entropyScalingPolynomial_limits :
    Tendsto entropyScalingPolynomialSamples atTop atTop ∧
      Tendsto (fun i : ℕ => (entropyScalingPolynomialSamples i : ℝ)*Real.log i^4/(i : ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ => (entropyScalingPolynomialSamples i : ℝ)*Real.log i/i) atTop atTop ∧
      Tendsto (fun i : ℕ => Real.log (entropyScalingPolynomialSamples i)/Real.log i) atTop (𝓝 (3/2)) := by
  have hS := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := Real.tendsto_log_atTop.comp hS
  have hF := (tendsto_rpow_atTop (show 0 < (3/2 : ℝ) by norm_num)).comp hS
  apply entropyScalingFloor_limits (fun i : ℕ => (i : ℝ)^(3/2 : ℝ)) hF
  · apply (entropyScalingLog_div_power_tendsto_zero (show 0 < (1/2 : ℝ) by norm_num) 4).congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    have he : (i : ℝ)^(3/2 : ℝ)*(i : ℝ)^(1/2 : ℝ) = (i : ℝ)^2 := by
      rw [← Real.rpow_add hi, show (3/2 : ℝ)+1/2 = 2 by norm_num, Real.rpow_two]
    rw [← he]
    field_simp [(Real.rpow_pos_of_pos hi (3/2 : ℝ)).ne', (Real.rpow_pos_of_pos hi (1/2 : ℝ)).ne']
  · have hs := ((tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp hS).atTop_mul_atTop₀ hL
    apply hs.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    have he : (i : ℝ)*(i : ℝ)^(1/2 : ℝ) = (i : ℝ)^(3/2 : ℝ) := by
      calc
        _ = (i : ℝ)^(1 : ℝ)*(i : ℝ)^(1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hi]; norm_num
    change (i : ℝ)^(1/2 : ℝ)*Real.log i = _
    rw [← he]
    field_simp [hi.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    rw [Real.log_rpow (zero_lt_one.trans hi)]
    field_simp [(Real.log_pos hi).ne']

/-- The `⌊S²/(ln S)^5⌋` trajectory in Corollary 1, with phase two. -/
theorem entropyScalingNearlyQuadratic_limits :
    Tendsto entropyScalingNearlyQuadraticSamples atTop atTop ∧
      Tendsto (fun i : ℕ => (entropyScalingNearlyQuadraticSamples i : ℝ)*Real.log i^4/(i : ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ => (entropyScalingNearlyQuadraticSamples i : ℝ)*Real.log i/i) atTop atTop ∧
      Tendsto (fun i : ℕ => Real.log (entropyScalingNearlyQuadraticSamples i)/Real.log i) atTop (𝓝 2) := by
  have hS := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := Real.tendsto_log_atTop.comp hS
  have hF : Tendsto (fun i : ℕ => (i : ℝ)^2/Real.log i^5) atTop atTop := by
    simpa only [Real.rpow_two] using entropyScalingPower_div_log_tendsto_atTop (a := 2) (by norm_num) 5
  apply entropyScalingFloor_limits (fun i : ℕ => (i : ℝ)^2/Real.log i^5) hF
  · apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL).congr'
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    change 1/Real.log i = _
    field_simp [(Real.log_pos hi).ne', (zero_lt_one.trans hi).ne']
  · have h := entropyScalingPower_div_log_tendsto_atTop (a := 1) (by norm_num) 4
    apply h.congr'
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    rw [Real.rpow_one]
    field_simp [(Real.log_pos hi).ne', (zero_lt_one.trans hi).ne']
  · have ht : Tendsto (fun i : ℕ => Real.log (Real.log i)/Real.log i) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp hL
      simp only [one_mul, add_zero, pow_one] at h
      exact h
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (ht.const_mul 5)
    rw [mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    have hi0 : 0 < (i : ℝ) := zero_lt_one.trans hi
    have hL0 : 0 < Real.log (i : ℝ) := Real.log_pos hi
    change 2-5*(Real.log (Real.log i)/Real.log i) = _
    rw [Real.log_div (pow_pos hi0 _).ne' (pow_pos hL0 _).ne', Real.log_pow, Real.log_pow]
    field_simp [hL0.ne']
    norm_num <;> ring

run_cmd do
  for declaration in #[``entropyScalingLinear_limits, ``entropyScalingPolynomial_limits,
      ``entropyScalingNearlyQuadratic_limits] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
