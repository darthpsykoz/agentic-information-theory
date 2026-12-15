import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinFejerWindow
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinUpperKernel
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedRadius
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.Tactic

/-! Transfer of cosine moments through the actual weighted real-line measure. -/

open Filter MeasureTheory Real Set VectorMeasure
open scoped ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem bernstein_scaledHat_integrable {d : ℝ} (hd : 0 < d) (k : ℝ) :
    Integrable (fun s => d*bernsteinGridHat k (d*s)) := by
  have hc : Continuous (fun s => d*bernsteinGridHat k (d*s)) := by
    unfold bernsteinGridHat
    fun_prop
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (k-1)/d) (b := (k+1)/d)) ?_)
  intro s hs
  by_contra hn
  apply hs
  change d*max (1-|d*s-k|) 0 = 0
  rw [max_eq_right, mul_zero]
  suffices 1 ≤ |d*s-k| by linarith
  rw [mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · have hh := (lt_div_iff₀ hd).1 (not_le.mp h)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh := (div_lt_iff₀ hd).1 (not_le.mp h)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Exact shifted-hat identity on the real line, with the Jacobian `d`. -/
theorem bernsteinFejerWindow_cos_scaled {d : ℝ} (hd : 0 < d) (k r : ℝ) :
    cos (k*(r/d))*bernsteinFejerWindow (r/d) =
      ∫ s : ℝ, (d*bernsteinGridHat k (d*s))*cos (s*r) := by
  rw [bernsteinFejerWindow_cos_mul]
  let b := (k-1)/d
  let c := (k+1)/d
  let f (s : ℝ) := bernsteinGridHat k (d*s)*cos (s*r)
  have hbc : b ≤ c := (div_le_div_iff_of_pos_right hd).2 (by linarith)
  have hsub : (fun v : ℝ => (1-|v|)*cos ((k+v)*(r/d))) =
      fun v => (1-|v|)*cos (((k+v)/d)*r) := by
    funext v
    apply congrArg (fun z => (1-|v|)*cos z)
    ring
  have hcomp : (∫ v in (-1 : ℝ)..1, (1-|v|)*cos (((k+v)/d)*r)) =
      ∫ v in (-1 : ℝ)..1, f (v/d+k/d) := by
    apply intervalIntegral.integral_congr
    intro v hv
    change (1-|v|)*cos (((k+v)/d)*r) =
      bernsteinGridHat k (d*(v/d+k/d))*cos ((v/d+k/d)*r)
    rw [show d*(v/d+k/d) = v+k by field_simp,
      show v/d+k/d = (k+v)/d by ring]
    unfold bernsteinGridHat
    rw [add_sub_cancel_right, max_eq_left]
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    exact sub_nonneg.mpr (abs_le.mpr hv)
  have hsupp : ∀ s ∉ Ioc b c, f s = 0 := by
    intro s hs
    have hh : 1 ≤ |d*s-k| := by
      rw [mem_Ioc, not_and_or] at hs
      rcases hs with h | h
      · have h' := (le_div_iff₀ hd).1 (le_of_not_gt h)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h' := (div_lt_iff₀ hd).1 (not_le.mp h)
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp [f,bernsteinGridHat,max_eq_right (sub_nonpos.mpr hh)]
  rw [hsub, hcomp, intervalIntegral.integral_comp_div_add f hd.ne' (k/d), smul_eq_mul,
    show (-1 : ℝ)/d+k/d = b by unfold b; ring, show (1 : ℝ)/d+k/d = c by unfold c; ring,
    intervalIntegral.integral_of_le hbc, setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

private theorem fejer_bound_integrable (ν : SignedMeasure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C) :
    ν.Integrable f := by
  haveI : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

/-- A bounded function integrated against the real signed witness is controlled by its total variation. -/
theorem bernstein_signed_integral_abs_le (ν : SignedMeasure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, |f r| ≤ C)
    (hν : ν.totalVariation univ ≤ 1) :
    |∫ᵛ r, f r ∂<•ν| ≤ C := by
  haveI : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  have hi : Integrable (fun r => ‖f r‖) ν.variation :=
    (fejer_bound_integrable ν hf (fun r => by simpa [Real.norm_eq_abs] using hb r)).norm
  have h₁ := VectorMeasure.norm_integral_le_integral_norm
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) |>.flip) (μ := ν) (f := f)
  have h₂ : (∫ r, ‖f r‖ ∂ν.variation) ≤ ∫ _ : ℝ, C ∂ν.variation :=
    integral_mono hi (integrable_const C) (fun r => by simpa [Real.norm_eq_abs] using hb r)
  have hm : ν.variation.real univ ≤ 1 := by
    have ht := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (show ν.variation univ ≤ 1 from ν.totalVariation_eq_variation ▸ hν)
    simpa [Measure.real] using ht
  calc
    _ ≤ ∫ r, ‖f r‖ ∂ν.variation := by simpa [Real.norm_eq_abs] using h₁
    _ ≤ _ := h₂
    _ = ν.variation.real univ * C := by rw [MeasureTheory.integral_const, smul_eq_mul]
    _ ≤ C := mul_le_of_le_one_left hC hm

/-- Fubini for the actual finite signed witness and the compactly supported shifted hat. -/
theorem bernsteinFejer_window_moment (ν : SignedMeasure ℝ) {d : ℝ} (hd : 0 < d) (k : ℝ) :
    (∫ᵛ r, cos (k*(r/d))*bernsteinFejerWindow (r/d) ∂<•ν) =
      ∫ s : ℝ, (d*bernsteinGridHat k (d*s))*realSignedCosineTransform ν s := by
  let w (s : ℝ) := d*bernsteinGridHat k (d*s)
  let S := Ioc ((k-1)/d) ((k+1)/d)
  let ρ : Measure ℝ := volume.restrict S
  have hρ : IsFiniteMeasure ρ := by
    dsimp [ρ,S]
    infer_instance
  let μ := ρ.toSignedMeasure
  have hμ : μ.variation = ρ := Measure.variation_toSignedMeasure
  have hμfin : IsFiniteMeasure μ.variation := hμ.symm ▸ hρ
  have hνfin : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  have hw : Continuous w := by unfold w bernsteinGridHat; fun_prop
  have hwbd (s : ℝ) : ‖w s‖ ≤ d := by
    change ‖d*max (1-|d*s-k|) 0‖ ≤ d
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd.le (le_max_right _ _))]
    exact mul_le_of_le_one_right hd.le (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)
  have hz (s : ℝ) (hs : s ∉ S) : w s = 0 := by
    have hh : 1 ≤ |d*s-k| := by
      change s ∉ Ioc ((k-1)/d) ((k+1)/d) at hs
      rw [mem_Ioc, not_and_or] at hs
      rcases hs with h | h
      · have h' := (le_div_iff₀ hd).1 (le_of_not_gt h)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h' := (div_lt_iff₀ hd).1 (not_le.mp h)
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp [w,bernsteinGridHat,max_eq_right (sub_nonpos.mpr hh)]
  have hf : Integrable (fun p : ℝ × ℝ => w p.2*cos (p.2*p.1)) (ν.variation.prod μ.variation) := by
    have hc : Continuous (fun p : ℝ × ℝ => w p.2*cos (p.2*p.1)) := by fun_prop
    apply (integrable_const d).mono' hc.aestronglyMeasurable
    filter_upwards with p
    rw [norm_mul]
    have hcos : ‖cos (p.2*p.1)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using abs_cos_le_one (p.2*p.1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hcos).trans (hwbd p.2)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hswap := VectorMeasure.integral_integral_swap (μ := ν) (ν := μ)
    (f := fun r s => w s*cos (s*r)) (B := B) (C := B) (A := B) (D := B)
    hf (by intro x y z; change z*(y*x) = y*(z*x); ring)
  change (∫ᵛ r, ∫ᵛ s, w s*cos (s*r) ∂<•μ ∂<•ν) =
    (∫ᵛ s, ∫ᵛ r, w s*cos (s*r) ∂<•ν ∂<•μ) at hswap
  simp_rw [show μ = ρ.toSignedMeasure from rfl, VectorMeasure.integral_toSignedMeasure] at hswap
  have hdensity (r : ℝ) : (∫ s, w s*cos (s*r) ∂ρ) =
      cos (k*(r/d))*bernsteinFejerWindow (r/d) := by
    rw [show ρ = volume.restrict S from rfl,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by simp [hz s hs])]
    exact (bernsteinFejerWindow_cos_scaled hd k r).symm
  simp_rw [hdensity] at hswap
  rw [hswap]
  have hinner (s : ℝ) :
      (∫ᵛ r, w s*cos (s*r) ∂<•ν) = w s*realSignedCosineTransform ν s := by
    change (∫ᵛ r, w s • cos (s*r) ∂<•ν) = _
    rw [VectorMeasure.integral_fun_smul, smul_eq_mul, realSignedCosineTransform]
  simp_rw [hinner]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by simp [hz s hs])

/-- Every low cosine mode is annihilated by the Fejér weight under the enlarged gap. -/
theorem bernsteinFejer_window_low_mode (ν : SignedMeasure ℝ) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ Icc (-(d+1)/d) ((d+1)/d), realSignedCosineTransform ν s = 0)
    {k : ℝ} (hk : |k| ≤ d) :
    (∫ᵛ r, cos (k*(r/d))*bernsteinFejerWindow (r/d) ∂<•ν) = 0 := by
  rw [bernsteinFejer_window_moment ν hd k]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with s
  change (d*bernsteinGridHat k (d*s))*realSignedCosineTransform ν s = 0
  by_cases hs : s ∈ Icc (-(d+1)/d) ((d+1)/d)
  · rw [hgap s hs, mul_zero]
  · have hks := abs_le.mp hk
    have h : 1 ≤ |d*s-k| := by
      rw [mem_Icc, not_and_or] at hs
      rcases hs with hl | hr
      · have h' := (lt_div_iff₀ hd).1 (not_le.mp hl)
        rw [abs_of_nonpos (by linarith [hks.1])]
        linarith [hks.1]
      · have h' := (div_lt_iff₀ hd).1 (not_le.mp hr)
        rw [abs_of_nonneg (by linarith [hks.2])]
        linarith [hks.2]
    simp [bernsteinGridHat,max_eq_right (sub_nonpos.mpr h)]

/-- A nonnegative high mode sees only frequencies above the positive gap. -/
theorem bernsteinFejer_window_high_mode (ν : SignedMeasure ℝ) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ Icc (-(d+1)/d) ((d+1)/d), realSignedCosineTransform ν s = 0)
    {k : ℝ} (hk : d+1 ≤ k) :
    (∫ᵛ r, cos (k*(r/d))*bernsteinFejerWindow (r/d) ∂<•ν) =
      ∫ s in Ioi ((d+1)/d), (d*bernsteinGridHat k (d*s))*realSignedCosineTransform ν s := by
  rw [bernsteinFejer_window_moment ν hd k]
  symm
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  by_cases hle : -(d+1)/d ≤ s
  · simp [hgap s ⟨hle, le_of_not_gt hs⟩]
  · have h' := (lt_div_iff₀ hd).1 (not_le.mp hle)
    have h : 1 ≤ |d*s-k| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    simp [bernsteinGridHat,max_eq_right (sub_nonpos.mpr h)]

/-- The actual cosine transform is measurable. -/
theorem bernstein_cosineProfile_measurable (ν : SignedMeasure ℝ) :
    Measurable (realSignedCosineTransform ν) := by
  have hν : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  have hc : Continuous (fun p : ℝ × ℝ => cos (p.1*p.2)) := by fun_prop
  exact (hc.stronglyMeasurable.integral_vectorMeasure_prod_right'
    (ν := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)).measurable

/-- The cosine transform of a variation-one signed measure is pointwise bounded by one. -/
theorem bernstein_cosineProfile_bound (ν : SignedMeasure ℝ) (hν : ν.totalVariation univ ≤ 1) (s : ℝ) :
    |realSignedCosineTransform ν s| ≤ 1 :=
  bernstein_signed_integral_abs_le ν
    (show Measurable (fun r => cos (s*r)) from (by fun_prop : Continuous (fun r => cos (s*r))).measurable)
    zero_le_one (fun _ => abs_cos_le_one _) hν

/-- The positive-gap integral of the interpolated density is the weighted tail of the actual moments. -/
theorem bernsteinFejer_density_pairing (ν : SignedMeasure ℝ) (hν : ν.totalVariation univ ≤ 1)
    {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ s ∈ Icc (-((d : ℝ)+1)/(d : ℝ)) (((d : ℝ)+1)/(d : ℝ)),
      realSignedCosineTransform ν s = 0) :
    (∫ s in Ioi (((d : ℝ)+1)/(d : ℝ)), bernsteinUpperDensity d s * realSignedCosineTransform ν s) =
      (d : ℝ)^2 * ∑' j : ℕ,
        (∫ᵛ r, cos (((d : ℝ)+j+1)*(r/d))*bernsteinFejerWindow (r/d) ∂<•ν) /
          (((d : ℝ)+j+1)*(((d : ℝ)+j+1)^2-1)) := by
  let D := ((d : ℝ)+1)/(d : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioi D)
  let k (j : ℕ) : ℝ := (d : ℝ)+j+1
  let a (j : ℕ) : ℝ := 1/(k j*((k j)^2-1))
  let w (j : ℕ) (s : ℝ) := (d : ℝ)*bernsteinGridHat (k j) ((d : ℝ)*s)
  let F (j : ℕ) (s : ℝ) := (d : ℝ)^2*a j*w j s*realSignedCosineTransform ν s
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha0 (j : ℕ) : 0 ≤ a j := by
    have hk : 1 < k j := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hk0 : 0 < k j := by linarith
    have hk' : 0 ≤ (k j)^2-1 := by nlinarith
    simp only [a, one_div]
    positivity
  have hw0 (j : ℕ) (s : ℝ) : 0 ≤ w j s :=
    mul_nonneg hd0.le (le_max_right _ _)
  have hwi (j : ℕ) : Integrable (w j) μ := (bernstein_scaledHat_integrable hd0 _).integrableOn
  have hFi (j : ℕ) : Integrable (F j) μ := by
    have hm : Measurable (F j) := by
      unfold F w
      have hc : Continuous (fun s => bernsteinGridHat (k j) ((d : ℝ)*s)) := by
        unfold bernsteinGridHat
        fun_prop
      exact ((hc.measurable.const_mul _).const_mul _).mul (bernstein_cosineProfile_measurable ν)
    refine ((hwi j).const_mul ((d : ℝ)^2*a j)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    change |(d : ℝ)^2*a j*w j s*realSignedCosineTransform ν s| ≤ _
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (ha0 j)) (hw0 j s))]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (sq_nonneg _) (ha0 j)) (hw0 j s)) (bernstein_cosineProfile_bound ν hν s)
  have hmass (j : ℕ) : (∫ s, w j s ∂μ) ≤ 1 := by
    change (∫ s in Ioi D, (d : ℝ)*bernsteinGridHat (k j) ((d : ℝ)*s)) ≤ 1
    rw [integral_const_mul, show
      (∫ s in Ioi D, bernsteinGridHat (k j) ((d : ℝ)*s)) =
        if j = 0 then 1/(2*(d : ℝ)) else 1/(d : ℝ) from bernsteinGridHat_gap_mass hd j]
    split_ifs <;> field_simp <;> linarith
  have hSa : Summable a := by
    by_contra h
    have ht : (∑' j : ℕ, a j) = 1/(2*(d : ℝ)*((d : ℝ)+1)) := bernstein_weight_tail hd
    rw [tsum_eq_zero_of_not_summable h] at ht
    exact (show 0 < 1/(2*(d : ℝ)*((d : ℝ)+1)) by positivity).ne ht
  have hFS : Summable (fun j => ∫ s, ‖F j s‖ ∂μ) := by
    apply (hSa.mul_left ((d : ℝ)^2)).of_nonneg_of_le
    · exact fun j => integral_nonneg (fun _ => norm_nonneg _)
    · intro j
      have hI := (hwi j).const_mul ((d : ℝ)^2*a j)
      have h := MeasureTheory.integral_mono (hFi j).norm hI (fun s => by
        rw [Real.norm_eq_abs]
        change |(d : ℝ)^2*a j*w j s*realSignedCosineTransform ν s| ≤ _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (ha0 j)) (hw0 j s))]
        exact mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (sq_nonneg _) (ha0 j)) (hw0 j s)) (bernstein_cosineProfile_bound ν hν s))
      rw [integral_const_mul] at h
      exact h.trans (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (ha0 j)) (hmass j))
  have he (s : ℝ) : bernsteinUpperDensity d s * realSignedCosineTransform ν s = ∑' j : ℕ, F j s := by
    unfold bernsteinUpperDensity
    rw [← tsum_mul_right]
    congr 1
    funext j
    unfold F w a k bernsteinGridHeight
    ring
  simp_rw [he]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hFi hFS, ← tsum_mul_left]
  congr 1
  funext j
  rw [show F j = fun s => ((d : ℝ)^2*a j)*(w j s*realSignedCosineTransform ν s) by
    funext s
    exact mul_assoc _ _ _]
  change (∫ s in Ioi D, ((d : ℝ)^2*a j)*(w j s*realSignedCosineTransform ν s)) = _
  have hj : (d : ℝ)+1 ≤ k j := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [integral_const_mul, ← bernsteinFejer_window_high_mode ν hd0 hgap hj]
  dsimp [a,k]
  ring

run_cmd do
  for declaration in #[``bernsteinFejerWindow_cos_scaled, ``bernstein_signed_integral_abs_le,
      ``bernsteinFejer_window_moment, ``bernsteinFejer_window_low_mode,
      ``bernsteinFejer_window_high_mode, ``bernstein_cosineProfile_measurable,
      ``bernstein_cosineProfile_bound, ``bernsteinFejer_density_pairing] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
