import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinWeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The actual interpolating Fejér density in the upper Bernstein bound. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A Fejér hat centered at `k` in grid coordinates. -/
noncomputable def bernsteinGridHat (k x : ℝ) : ℝ := max (1-|x-k|) 0

/-- The coefficient at the `k`th Fejér grid node. -/
noncomputable def bernsteinGridHeight (d k : ℝ) : ℝ := d^3/(k*(k^2-1))

/-- The piecewise-linear density in the printed finite-degree upper bound. -/
noncomputable def bernsteinUpperDensity (d : ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, bernsteinGridHeight d ((d : ℝ)+j+1) * bernsteinGridHat ((d : ℝ)+j+1) ((d : ℝ)*s)

private theorem bernsteinGridHat_zero {k x : ℝ} (h : 1 ≤ |x-k|) : bernsteinGridHat k x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private theorem bernsteinGridHeight_ge_node {d k : ℝ} (hd : 0 < d) (hk : 1 < k) :
    1/(k/d)^3 ≤ bernsteinGridHeight d k := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hden : 0 < k*(k^2-1) := mul_pos hk0 (by nlinarith)
  have hle : k*(k^2-1) ≤ k^3 := by nlinarith
  unfold bernsteinGridHeight
  rw [div_pow, one_div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg hd.le _) hden hle

private theorem bernsteinUpperDensity_interp {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : ((d : ℝ)+1)/(d : ℝ) ≤ s) :
    let x := (d : ℝ)*s
    let k := ⌊x⌋₊
    let t := x-(k : ℝ)
    bernsteinUpperDensity d s = (1-t)*bernsteinGridHeight d k + t*bernsteinGridHeight d ((k : ℝ)+1) := by
  intro x k t
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx : (d : ℝ)+1 ≤ x := by
    have h := (div_le_iff₀ hd0).mp hs
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hk : d+1 ≤ k := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hxk : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  let j := k-(d+1)
  have hj : d+j+1 = k := by unfold j; omega
  have hj' : (d : ℝ)+(j : ℝ)+1 = (k : ℝ) := by exact_mod_cast hj
  have hnext : (d : ℝ)+((j+1 : ℕ) : ℝ)+1 = (k : ℝ)+1 := by push_cast; linarith
  have hzero (b : ℕ) (hb : b ∉ ({j,j+1} : Finset ℕ)) :
      bernsteinGridHeight d ((d : ℝ)+b+1)*bernsteinGridHat ((d : ℝ)+b+1) x = 0 := by
    suffices h : 1 ≤ |x-((d : ℝ)+(b : ℝ)+1)| by rw [bernsteinGridHat_zero h, mul_zero]
    have hb1 : b ≠ j := by intro he; exact hb (by simp [he])
    have hb2 : b ≠ j+1 := by intro he; exact hb (by simp [he])
    by_cases h : b < j
    · have hh : (b : ℝ)+1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hh : (j : ℝ)+2 ≤ b := by exact_mod_cast (show j+2 ≤ b by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  change (∑' b : ℕ, bernsteinGridHeight d ((d : ℝ)+b+1)*bernsteinGridHat ((d : ℝ)+b+1) x) = _
  rw [tsum_eq_sum hzero, Finset.sum_pair (by omega : j ≠ j+1), hj', hnext]
  have hleft : bernsteinGridHat k x = 1-t := by
    unfold bernsteinGridHat t
    rw [abs_of_nonneg (sub_nonneg.mpr hkx),max_eq_left (by linarith)]
  have hright : bernsteinGridHat ((k : ℝ)+1) x = t := by
    unfold bernsteinGridHat t
    rw [abs_of_nonpos (sub_nonpos.mpr hxk.le),max_eq_left (by linarith)]
    ring
  rw [hleft,hright]
  ring

/-- The actual Fejér interpolant dominates `s⁻³` at and above the upper-bound gap. -/
theorem bernsteinUpperDensity_dominates {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : ((d : ℝ)+1)/(d : ℝ) ≤ s) : 1/s^3 ≤ bernsteinUpperDensity d s := by
  let x := (d : ℝ)*s
  let k := ⌊x⌋₊
  let t := x-(k : ℝ)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx : (d : ℝ)+1 ≤ x := by have h := (div_le_iff₀ hd0).mp hs; linarith
  have hx0 : 0 ≤ x := by linarith
  have hk : d+1 ≤ k := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hxk : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  have ht0 : 0 ≤ t := sub_nonneg.mpr hkx
  have ht1 : 0 ≤ 1-t := by unfold t; linarith
  have hsum : (1-t)+t = 1 := by ring
  have hcombo : (1-t)*((k : ℝ)/(d : ℝ)) + t*(((k : ℝ)+1)/(d : ℝ)) = s := by
    unfold t x
    field_simp [hd0.ne']
    ring
  have hp : 0 < (k : ℝ)/(d : ℝ) := div_pos (zero_lt_one.trans hk') hd0
  have hq : 0 < ((k : ℝ)+1)/(d : ℝ) := div_pos (by linarith) hd0
  have hs0 : 0 < s := (div_pos (by positivity) hd0).trans_le hs
  have htangent (v : ℝ) (hv : 0 < v) :
      (4*s-3*v)/s^4 ≤ 1/v^3 := by
    apply (div_le_div_iff₀ (pow_pos hs0 _) (pow_pos hv _)).2
    have h := mul_nonneg (sq_nonneg (v-s))
      (show 0 ≤ 3*v^2+2*v*s+s^2 by positivity)
    nlinarith only [h]
  have hjensen : 1/s^3 ≤ (1-t) * (1/((k : ℝ)/(d : ℝ))^3) +
      t * (1/(((k : ℝ)+1)/(d : ℝ))^3) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (htangent _ hp) ht1)
      (mul_le_mul_of_nonneg_left (htangent _ hq) ht0)
    have heq : (1-t)*((4*s-3*((k : ℝ)/(d : ℝ)))/s^4) +
        t*((4*s-3*(((k : ℝ)+1)/(d : ℝ)))/s^4) = 1/s^3 := by
      calc
        _ = (4*s*((1-t)+t) - 3*((1-t)*((k : ℝ)/(d : ℝ)) +
            t*(((k : ℝ)+1)/(d : ℝ))))/s^4 := by ring
        _ = _ := by rw [hcombo, hsum]; field_simp; ring
    exact heq ▸ h
  have he : bernsteinUpperDensity d s = (1-t)*bernsteinGridHeight d k + t*bernsteinGridHeight d ((k : ℝ)+1) :=
    bernsteinUpperDensity_interp hd hs
  rw [he]
  simp only [one_div]
  have hn₁ := bernsteinGridHeight_ge_node hd0 hk'
  have hn₂ := bernsteinGridHeight_ge_node hd0 (show 1 < (k : ℝ)+1 by linarith)
  have hv : (1-t) * (1/((k : ℝ)/(d : ℝ))^3) + t * (1/(((k : ℝ)+1)/(d : ℝ))^3) ≤
      (1-t)*bernsteinGridHeight d k + t*bernsteinGridHeight d ((k : ℝ)+1) :=
    add_le_add (mul_le_mul_of_nonneg_left hn₁ ht1) (mul_le_mul_of_nonneg_left hn₂ ht0)
  simpa only [one_div] using hjensen.trans hv

private theorem continuous_bernsteinGridHat (k : ℝ) : Continuous (bernsteinGridHat k) := by
  unfold bernsteinGridHat
  fun_prop

private theorem integrable_bernsteinGridHat (k : ℝ) : Integrable (bernsteinGridHat k) := by
  apply (continuous_bernsteinGridHat k).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := k-1) (b := k+1))
  intro x hx
  by_contra hn
  apply hx
  apply bernsteinGridHat_zero
  rw [mem_Icc, not_and_or] at hn
  rcases hn with hlo | hhi
  · rw [abs_of_nonpos (by linarith [not_le.mp hlo])]
    linarith [not_le.mp hlo]
  · rw [abs_of_nonneg (by linarith [not_le.mp hhi])]
    linarith [not_le.mp hhi]

private theorem bernsteinGridHat_left_mass (k : ℝ) :
    (∫ x in k-1..k, bernsteinGridHat k x) = 1/2 := by
  have hu : k-1 ≤ k := by linarith
  calc
    (∫ x in k-1..k, bernsteinGridHat k x) = ∫ x in k-1..k, x-(k-1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      rw [bernsteinGridHat, abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
      ring
    _ = 1/2 := by
      rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem bernsteinGridHat_right_mass (k : ℝ) :
    (∫ x in k..k+1, bernsteinGridHat k x) = 1/2 := by
  have hu : k ≤ k+1 := by linarith
  calc
    (∫ x in k..k+1, bernsteinGridHat k x) = ∫ x in k..k+1, (k+1)-x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      rw [bernsteinGridHat, abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
      ring
    _ = 1/2 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem bernsteinGridHat_Ioi_eq_interval {a k l : ℝ} (hal : a ≤ l)
    (hlu : l ≤ k+1) (h : ∀ x ∈ Ioi a, x ≤ l → bernsteinGridHat k x = 0) :
    (∫ x in Ioi a, bernsteinGridHat k x) = ∫ x in l..k+1, bernsteinGridHat k x := by
  rw [intervalIntegral.integral_of_le hlu, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc l (k+1)
  · simp [hx, hal.trans_lt hx.1]
  · by_cases ha : x ∈ Ioi a
    · have he : bernsteinGridHat k x = 0 := by
        rw [mem_Ioc, not_and_or] at hx
        rcases hx with hlo | hhi
        · exact h x ha (le_of_not_gt hlo)
        · apply bernsteinGridHat_zero
          rw [abs_of_nonneg (by linarith [not_le.mp hhi])]
          linarith [not_le.mp hhi]
      simp [ha, hx, he]
    · simp [ha,hx]

/-- Each Fejér hat has area `1/d` above the gap, except for the boundary half hat. -/
theorem bernsteinGridHat_gap_mass {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (∫ s in Ioi (((d : ℝ)+1)/(d : ℝ)),
      bernsteinGridHat ((d : ℝ)+j+1) ((d : ℝ)*s)) =
      if j = 0 then 1/(2*(d : ℝ)) else 1/(d : ℝ) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [integral_comp_mul_left_Ioi _ _ hd0, mul_div_cancel₀ _ hd0.ne', smul_eq_mul]
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero, add_zero, ite_true]
    rw [bernsteinGridHat_Ioi_eq_interval (le_refl _) (by linarith)
      (by intro x hx hx'; exact False.elim (not_lt_of_ge hx' hx)), bernsteinGridHat_right_mass]
    ring
  · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    let k : ℝ := (d : ℝ)+j+1
    have hcont := continuous_bernsteinGridHat k
    simp only [ite_eq_right hj]
    change (d : ℝ)⁻¹ * (∫ x in Ioi ((d : ℝ)+1), bernsteinGridHat k x) = _
    rw [bernsteinGridHat_Ioi_eq_interval (l := k-1) (by dsimp [k]; linarith) (by linarith)
      (by
        intro x _ hx
        apply bernsteinGridHat_zero
        rw [abs_of_nonpos (by linarith)]
        linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (b := k)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      bernsteinGridHat_left_mass, bernsteinGridHat_right_mass]
    ring

private theorem bernsteinWeightSummable {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun j : ℕ =>
      1/(((d : ℝ)+j+1)*(((d : ℝ)+j+1)^2-1))) := by
  by_contra h
  have hsum := bernstein_weight_tail hd
  rw [tsum_eq_zero_of_not_summable h] at hsum
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (show 0 < 1/(2*(d : ℝ)*((d : ℝ)+1)) by positivity).ne hsum

/-- Integrability and total mass of the Fejér interpolant above the positive gap. -/
theorem bernsteinUpperDensity_gap_mass {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (bernsteinUpperDensity d) (Ioi (((d : ℝ)+1)/(d : ℝ))) ∧
      (∫ s in Ioi (((d : ℝ)+1)/(d : ℝ)), bernsteinUpperDensity d s) =
        (d : ℝ)/(2*((d : ℝ)+2)) := by
  let D : ℝ := ((d : ℝ)+1)/(d : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioi D)
  let k (j : ℕ) : ℝ := (d : ℝ)+j+1
  let a (j : ℕ) : ℝ := 1/(k j*((k j)^2-1))
  let F (j : ℕ) (s : ℝ) : ℝ := bernsteinGridHeight d (k j)*bernsteinGridHat (k j) ((d : ℝ)*s)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha (j : ℕ) : 0 ≤ a j := by
    have hk : 1 < k j := by change 1 < (d : ℝ)+(j : ℝ)+1; linarith [Nat.cast_nonneg (α := ℝ) j]
    unfold a
    have hk' : 0 < k j := by linarith
    have hs : 0 < (k j)^2-1 := by nlinarith
    positivity
  have hF0 (j : ℕ) (s : ℝ) : 0 ≤ F j s := by
    have he : bernsteinGridHeight d (k j) = (d : ℝ)^3*a j := by simp [bernsteinGridHeight,a,div_eq_mul_inv]
    unfold F bernsteinGridHat
    rw [he]
    exact mul_nonneg (mul_nonneg (pow_nonneg hd0.le _) (ha j)) (le_max_right _ _)
  have hFi (j : ℕ) : Integrable (F j) μ := by
    exact (((integrable_bernsteinGridHat (k j)).comp_mul_left' hd0.ne').const_mul _).integrableOn
  have hFa (j : ℕ) : (∫ s, F j s ∂μ) =
      (d : ℝ)^2*a j - if j = 0 then (d : ℝ)^2*a 0/2 else 0 := by
    change (∫ s in Ioi D, bernsteinGridHeight d (k j) *
      bernsteinGridHat (k j) ((d : ℝ)*s)) = _
    rw [integral_const_mul, show (∫ s in Ioi D, bernsteinGridHat (k j) ((d : ℝ)*s)) =
        if j = 0 then 1/(2*(d : ℝ)) else 1/(d : ℝ) from bernsteinGridHat_gap_mass hd j]
    by_cases hj : j = 0
    · subst j
      simp only [ite_true, bernsteinGridHeight, a]
      field_simp [hd0.ne']
      <;> ring
    · simp only [ite_eq_right hj, sub_zero, bernsteinGridHeight, a]
      field_simp [hd0.ne']
  have hSa : Summable a := bernsteinWeightSummable hd
  have hone : Summable (fun j : ℕ => if j = 0 then (d : ℝ)^2*a 0/2 else 0) := by
    apply summable_of_hasFiniteSupport
    apply (finite_singleton (0 : ℕ)).subset
    intro j hj
    by_contra hn
    exact hj (by simp [show j ≠ 0 from hn])
  have hSFa : Summable (fun j : ℕ => ∫ s, F j s ∂μ) := by
    simp_rw [hFa]
    exact (hSa.mul_left _).sub hone
  have hFS : Summable (fun j : ℕ => ∫ s, ‖F j s‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 _ _)] using hSFa
  constructor
  · change Integrable (fun s => ∑' j : ℕ, F j s) μ
    have hFm (j : ℕ) : Measurable (F j) := by
      unfold F
      exact ((continuous_bernsteinGridHat (k j)).comp (continuous_const.mul continuous_id)).measurable.const_mul _
    refine ⟨(Measurable.tsum hFm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun j => hF0 j _))]
    have hsum (s : ℝ) : Summable (fun j => F j s) := by
      apply (hSa.mul_left ((d : ℝ)^3)).of_norm_bounded
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 j s)]
      change bernsteinGridHeight d (k j)*bernsteinGridHat (k j) ((d : ℝ)*s) ≤ (d : ℝ)^3*a j
      rw [show bernsteinGridHeight d (k j) = (d : ℝ)^3*a j by simp [bernsteinGridHeight,a,div_eq_mul_inv]]
      apply mul_le_of_le_one_right (by exact mul_nonneg (pow_nonneg hd0.le _) (ha j))
      unfold bernsteinGridHat
      exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
    simp_rw [ENNReal.ofReal_tsum_of_nonneg (fun j => hF0 j _) (hsum _)]
    have hmeas (j : ℕ) : AEMeasurable (fun s => ENNReal.ofReal (F j s)) μ :=
      (ENNReal.measurable_ofReal.comp (hFm j)).aemeasurable
    rw [lintegral_tsum hmeas]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hFi _) (Eventually.of_forall (hF0 _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hF0 j)) hSFa]
    exact ENNReal.ofReal_lt_top
  · change (∫ s, ∑' j : ℕ, F j s ∂μ) = _
    rw [← integral_tsum_of_summable_integral_norm hFi hFS]
    simp_rw [hFa]
    rw [(hSa.mul_left ((d : ℝ)^2)).tsum_sub hone, tsum_ite_eq,
      tsum_mul_left, show (∑' j : ℕ, a j) = _ from bernstein_weight_tail hd]
    have hK : 0 < ((d : ℝ)+1)^2-1 := by nlinarith
    simp only [a, k, Nat.cast_zero, add_zero]
    field_simp [hd0.ne', hK.ne', show (d : ℝ)+1 ≠ 0 by positivity,
      show (d : ℝ)+2 ≠ 0 by positivity]
    ring

/-- The exact excess of the affine interpolant over the inverse-cube spectral density. -/
theorem bernsteinUpperDensity_excess {d : ℕ} (hd : 1 ≤ d) :
    (∫ s in Ioi (((d : ℝ)+1)/(d : ℝ)), (bernsteinUpperDensity d s - 1/s^3)) =
      (d : ℝ)/(2*((d : ℝ)+1)^2*((d : ℝ)+2)) := by
  let D : ℝ := ((d : ℝ)+1)/(d : ℝ)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D := by unfold D; positivity
  have he : (fun s : ℝ => 1/s^3) =ᵐ[volume.restrict (Ioi D)] (fun s => s ^ (-(3 : ℝ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi D) measurableSet_Ioi] with s hs
    rw [Real.rpow_neg (hD.le.trans (le_of_lt hs)), Real.rpow_ofNat, one_div]
  obtain ⟨hi,hm⟩ := bernsteinUpperDensity_gap_mass hd
  change (∫ s in Ioi D, (bernsteinUpperDensity d s - 1/s^3)) = _
  rw [integral_sub hi (((integrableOn_Ioi_rpow_iff hD).2 (by norm_num : (-3 : ℝ) < -1)).congr he.symm),
    integral_congr_ae he, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hD, hm]
  rw [show -(3 : ℝ)+1 = -(2 : ℝ) by norm_num, Real.rpow_neg hD.le, Real.rpow_ofNat]
  dsimp [D]
  field_simp [hd0.ne', show (d : ℝ)+1 ≠ 0 by positivity, show (d : ℝ)+2 ≠ 0 by positivity]
  ring

run_cmd do
  for declaration in #[``bernsteinUpperDensity, ``bernsteinUpperDensity_dominates, ``bernsteinGridHat_gap_mass,
      ``bernsteinUpperDensity_gap_mass, ``bernsteinUpperDensity_excess] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
