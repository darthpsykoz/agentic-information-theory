import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.TwoPhaseBoosting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The numerical rate of the two-phase bit-error iteration. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Filter
open scoped Topology

/-- The phase-two degree cutoff from the manuscript. -/
noncomputable def boostingDepth (m : ℕ) : ℕ := ⌊log2 (m : ℝ) / 4⌋₊

theorem boostingDepth_four_le_log {m : ℕ} (hm : 1 ≤ m) :
    4 * (boostingDepth m : ℝ) ≤ log2 (m : ℝ) := by
  have hLog : 0 ≤ log2 (m : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  have h := Nat.floor_le (div_nonneg hLog (by norm_num : (0:ℝ) ≤ 4))
  exact (by unfold boostingDepth; linarith : 4 * (boostingDepth m : ℝ) ≤ log2 (m : ℝ))

private theorem boosting_depth_powers {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ)^boostingDepth m ≤ (m : ℝ)^(1/4:ℝ) ∧
      (m : ℝ)^(1/4:ℝ) ≤ 2*(2 : ℝ)^boostingDepth m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (2 : ℝ)^(log2 (m : ℝ)/4) = (m : ℝ)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos hm']
    congr 1
    unfold log2
    field_simp
  constructor
  · rw [← he, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [boostingDepth_four_le_log hm]
  · rw [← he, ← pow_succ', ← Real.rpow_natCast, Nat.cast_succ]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (Nat.lt_floor_add_one (log2 (m : ℝ)/4)).le

/-- The endpoint at the end of phase one is exponentially small in
the square root of the block dimension. -/
theorem eventual_first_phase_endpoint {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
      (γ/2)*Real.sqrt (m : ℝ) ≤ (s : ℝ) →
      (3/4 : ℝ)^s / (2*δ) ≤ Real.exp (-a * Real.sqrt (m : ℝ)) := by
  let a := γ/4 * Real.log (4/3)
  have hLn : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have ha : 0 < a := mul_pos (div_pos hγ (by norm_num)) hLn
  refine ⟨a, ha, ?_⟩
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hSqrt.eventually_ge_atTop ((2*δ)⁻¹/a)] with m hm s hs
  have hL : (2*δ)⁻¹ ≤ a * Real.sqrt (m : ℝ) := by
    simpa only [mul_comm (Real.sqrt (m:ℝ)) a] using (div_le_iff₀ ha).mp hm
  have hComp : (2*δ)⁻¹ ≤ Real.exp (a * Real.sqrt (m : ℝ)) := by
    linarith [Real.add_one_le_exp (a * Real.sqrt (m : ℝ))]
  have hPow : (3/4:ℝ)^s ≤ Real.exp (-(2*a) * Real.sqrt (m : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/4)]
    apply Real.exp_le_exp.mpr
    rw [show (3/4:ℝ) = (4/3)⁻¹ by norm_num, Real.log_inv]
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left hs hLn.le]
  calc
    _ = (3/4:ℝ)^s * (2*δ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp (-(2*a) * Real.sqrt (m : ℝ)) * Real.exp (a * Real.sqrt (m : ℝ)) :=
      mul_le_mul hPow hComp (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The printed phase-two factor admits a polynomial contraction uniformly
over errors below the phase-one endpoint. -/
theorem eventual_second_phase_factor {k : ℕ} (W : DMC Bool (Fin k)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (-a*Real.sqrt (m : ℝ)) →
      0 ≤ smallErrorFactor (d := boostingDepth m) W t ∧
        smallErrorFactor (d := boostingDepth m) W t ≤ (m : ℝ)^(-(1/8:ℝ)) := by
  let C := productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W))
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let B := max 81 (max (4*Real.log C/a) (4/a))
  have hAtTop : Tendsto (fun m : ℕ => (m : ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hAtTop.eventually_ge_atTop B] with m hm hLarge p hp hPhase
  let t := (m : ℝ)^(1/4:ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < t := Real.rpow_pos_of_pos hm' _
  have ht₂ : t^2 = Real.sqrt (m : ℝ) := by
    dsimp [t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm'.le]
    norm_num
  obtain ⟨hDepthUpper, hDepthLower⟩ := boosting_depth_powers hm
  change (2 : ℝ)^boostingDepth m ≤ t at hDepthUpper
  change t ≤ 2*(2 : ℝ)^boostingDepth m at hDepthLower
  change B ≤ t at hLarge
  have ht₈₁ : 81 ≤ t := (le_max_left _ _).trans hLarge
  have htc : 4*Real.log C/a ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hLarge
  have htA : 4/a ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hLarge
  have hCpow : C ^ (2 ^ boostingDepth m : ℕ) ≤ Real.exp (Real.log C * t) := by
    rw [← Real.rpow_def_of_pos hC₀, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hC
    exact_mod_cast hDepthUpper
  have hSqrt : Real.sqrt p ≤ Real.exp (-(a/2)*t^2) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [Real.sq_sqrt hp, pow_two, ← Real.exp_add, show -(a/2)*t^2 + -(a/2)*t^2 = -a*t^2 by ring, ht₂]
    exact hPhase
  have hExp : Real.exp (Real.log C*t - (a/2)*t^2) ≤ t⁻¹ := by
    have htc' : 4*Real.log C ≤ t*a := (div_le_iff₀ ha).mp htc
    have hta' : 4 ≤ t*a := (div_le_iff₀ ha).mp htA
    have htBound : t ≤ Real.exp ((a/4)*t^2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hta' ht.le, Real.add_one_le_exp ((a/4)*t^2)]
    calc
      _ ≤ Real.exp (-((a/4)*t^2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right htc' ht.le]
      _ = (Real.exp ((a/4)*t^2))⁻¹ := Real.exp_neg _
      _ ≤ _ := inv_anti₀ ht htBound
  have hProduct : C ^ (2 ^ boostingDepth m : ℕ) * Real.sqrt p ≤ t⁻¹ := calc
    _ ≤ Real.exp (Real.log C*t) * Real.exp (-(a/2)*t^2) :=
      mul_le_mul hCpow hSqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (Real.log C*t - (a/2)*t^2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := hExp
  have hReciprocal : ((2:ℝ)^boostingDepth m)⁻¹ ≤ 2*t⁻¹ := by
    have he : t/2 ≤ (2:ℝ)^boostingDepth m := by linarith
    have hi := inv_anti₀ (half_pos ht) he
    simpa [inv_div, div_eq_mul_inv] using hi
  have hNine : 9*t⁻¹ ≤ (m : ℝ)^(-(1/8:ℝ)) := by
    have hRoot : 9 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by norm_num; exact ht₈₁)
    have hMul : 9 * Real.sqrt t ≤ t := by
      have hu := mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg t)
      rw [← sq, Real.sq_sqrt ht.le] at hu
      exact hu
    have he : Real.sqrt t = (m : ℝ)^(1/8:ℝ) := by
      dsimp [t]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm'.le]
      norm_num
    rw [Real.rpow_neg hm'.le, ← he, ← one_div, ← one_div, mul_one_div]
    exact (div_le_div_iff₀ ht (Real.sqrt_pos.mpr ht)).mpr (by simpa using hMul)
  change 0 ≤ 3*(C^(2^boostingDepth m : ℕ)*Real.sqrt p + ((2:ℝ)^boostingDepth m)⁻¹) ∧ _
  constructor
  · positivity
  · exact (show 3*(C^(2^boostingDepth m : ℕ)*Real.sqrt p + ((2:ℝ)^boostingDepth m)⁻¹) ≤ 9*t⁻¹ by
      linarith [hProduct, hReciprocal]).trans hNine

run_cmd do
  for result in #[``boostingDepth_four_le_log, ``eventual_first_phase_endpoint, ``eventual_second_phase_factor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
