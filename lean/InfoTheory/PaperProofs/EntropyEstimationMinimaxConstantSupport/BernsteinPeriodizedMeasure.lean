import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPeriodization
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPolynomialDual
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The positive measure lift and the signed cosine law in the Bernstein lower bound. -/

open Filter MeasureTheory Real Set VectorMeasure
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The angle associated with a point on the approximation interval, in unit periods. -/
noncomputable def bernsteinAngle (x : BernsteinInterval) : ℝ :=
  arccos (1-2*(x : ℝ))/(2*π)

private theorem bernsteinAngle_continuous : Continuous bernsteinAngle := by
  unfold bernsteinAngle
  fun_prop

private noncomputable def periodizedRadius (d : ℝ) (m : ℤ) (x : BernsteinInterval) : ℝ :=
  2*π*d*(bernsteinAngle x+m)

private noncomputable def periodizedPoint (d : ℝ) (m : ℤ) (x : BernsteinInterval) : ℝ≥0 :=
  entropyRadiusSquared (periodizedRadius d m x)

private noncomputable def periodizedWeight (m : ℤ) (x : BernsteinInterval) : ℝ≥0 :=
  ⟨bernsteinFejerWindow (2*π*(bernsteinAngle x+m)), (bernsteinFejerWindow_mem_Icc _).1⟩

private theorem periodizedPoint_measurable (d : ℝ) (m : ℤ) : Measurable (periodizedPoint d m) := by
  have h : Continuous (periodizedRadius d m) := by
    unfold periodizedRadius
    exact (bernsteinAngle_continuous.add_const _).const_mul _
  have hsq : Continuous entropyRadiusSquared := (continuous_id.pow 2 |>.div_const 4).subtype_mk _
  exact (hsq.comp h).measurable

private theorem periodizedWeight_continuous (m : ℤ) :
    Continuous (periodizedWeight m) :=
  (bernsteinFejerWindow_continuous.comp
    ((bernsteinAngle_continuous.add_const _).const_mul _)).subtype_mk _

private theorem periodizedWeight_measurable (m : ℤ) :
    Measurable (fun x => (periodizedWeight m x : ℝ≥0∞)) :=
  (ENNReal.continuous_coe.comp (periodizedWeight_continuous m)).measurable

/-- The Fejér-weighted periodization on the squared radius axis. -/
noncomputable def bernsteinPeriodizedMeasure (d : ℝ) (μ : Measure BernsteinInterval) : Measure ℝ≥0 :=
  Measure.sum (fun m : ℤ => Measure.map (periodizedPoint d m)
    (μ.withDensity fun x => (periodizedWeight m x : ℝ≥0∞)))

private theorem periodizedWeights_sum (x : BernsteinInterval) :
    (∑' m : ℤ, (periodizedWeight m x : ℝ≥0∞)) = 1 := by
  have he (m : ℤ) : (periodizedWeight m x : ℝ≥0∞) =
      ENNReal.ofReal (bernsteinFejerWindow (2*π*(bernsteinAngle x+m))) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (bernsteinFejerWindow_mem_Icc _).1)
    (summable_bernsteinFejer_periodization (bernsteinAngle x)), bernsteinFejer_periodization_mass,
    ENNReal.ofReal_one]

/-- The lift preserves the mass of every positive measure. -/
theorem bernsteinPeriodizedMeasure_mass (d : ℝ) (μ : Measure BernsteinInterval) :
    bernsteinPeriodizedMeasure d μ univ = μ univ := by
  unfold bernsteinPeriodizedMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (periodizedPoint_measurable d _) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_tsum (fun m => (periodizedWeight_measurable m).aemeasurable)]
  simp_rw [periodizedWeights_sum]
  simp

/-- Bounded continuous pairings of the positive periodization are the actual Fejér sums. -/
theorem bernsteinPeriodizedMeasure_integral (d : ℝ) (μ : Measure BernsteinInterval)
    [IsFiniteMeasure μ] (f : ℝ≥0 → ℝ) (hf : Continuous f) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ y, ‖f y‖ ≤ B) :
    (∫ y, f y ∂bernsteinPeriodizedMeasure d μ) =
      ∫ x, ∑' m : ℤ, (periodizedWeight m x : ℝ)*f (periodizedPoint d m x) ∂μ := by
  let P := bernsteinPeriodizedMeasure d μ
  have hP : IsFiniteMeasure P := ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  have hi : Integrable f P := (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  let F (m : ℤ) (x : BernsteinInterval) := (periodizedWeight m x : ℝ)*f (periodizedPoint d m x)
  have hFm (m : ℤ) : Measurable (F m) := NNReal.continuous_coe.measurable.comp
    (periodizedWeight_continuous m).measurable |>.mul (hf.measurable.comp (periodizedPoint_measurable d m))
  have hdom (m : ℤ) (x : BernsteinInterval) : ‖F m x‖ₑ ≤ ENNReal.ofReal B*(periodizedWeight m x : ℝ≥0∞) := by
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal (show ‖F m x‖ ≤ B*(periodizedWeight m x : ℝ) by
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (periodizedWeight m x : ℝ) from NNReal.coe_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hb (periodizedPoint d m x))
        (periodizedWeight m x).property)).trans_eq
    rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_coe_nnreal]
  have hsum : ∑' m : ℤ, ∫⁻ x, ‖F m x‖ₑ ∂μ ≠ ⊤ := by
    have h : (∑' m : ℤ, ∫⁻ x, ‖F m x‖ₑ ∂μ) ≤ ENNReal.ofReal B*μ univ := by
      calc
        _ ≤ ∑' m : ℤ, ∫⁻ x, ENNReal.ofReal B*(periodizedWeight m x : ℝ≥0∞) ∂μ :=
          tsum_le_tsum fun m => lintegral_mono (hdom m)
        _ = _ := by
          simp_rw [lintegral_const_mul _ (periodizedWeight_measurable _)]
          rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun m => (periodizedWeight_measurable m).aemeasurable)]
          simp_rw [periodizedWeights_sum]
          simp
    exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  rw [MeasureTheory.integral_tsum (fun m => (hFm m).aestronglyMeasurable) hsum]
  change (∫ y, f y ∂P) = ∑' m, ∫ x, F m x ∂μ
  unfold P bernsteinPeriodizedMeasure
  rw [integral_sum_measure hi]
  congr 1
  funext m
  rw [integral_map_of_stronglyMeasurable (periodizedPoint_measurable d m) hf.stronglyMeasurable,
    integral_withDensity_eq_integral_smul (periodizedWeight_continuous m).measurable]
  rfl

/-- The cosine moment of the compact approximation measure at an integer frequency. -/
noncomputable def bernsteinCosineMoment (μ : Measure BernsteinInterval) (k : ℤ) : ℝ :=
  ∫ x, cos (k*arccos (1-2*(x : ℝ))) ∂μ

private theorem bernsteinRadius_cos (d s : ℝ) (m : ℤ) (x : BernsteinInterval) :
    cos (2*s*Real.sqrt (periodizedPoint d m x : ℝ)) =
      cos (2*π*(bernsteinAngle x+m)*(d*s)) := by
  let r := periodizedRadius d m x
  have hr : 2*Real.sqrt (r^2/4) = |r| := by
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq_eq_abs, show Real.sqrt 4 = 2 by norm_num]
    ring
  change cos (2*s*Real.sqrt (r^2/4)) = _
  rw [show 2*s*Real.sqrt (r^2/4) = s*(2*Real.sqrt (r^2/4)) by ring, hr]
  have he : cos (s*|r|) = cos (s*r) := by
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, cos_neg]
  rw [he]
  unfold r periodizedRadius
  congr 1
  ring

private theorem bernsteinAngle_cos (x : BernsteinInterval) (k : ℤ) :
    cos (2*π*bernsteinAngle x*k) = cos (k*arccos (1-2*(x : ℝ))) := by
  unfold bernsteinAngle
  apply congrArg cos
  field_simp [Real.pi_pos.ne']

private theorem finite_hat_support (α : ℝ) :
    ∃ S : Finset ℤ, ∀ k : ℤ, k ∉ S → bernsteinGridHat (k : ℝ) α = 0 := by
  refine ⟨Finset.Icc (⌊α-1⌋ : ℤ) ⌈α+1⌉, ?_⟩
  intro k hk
  rw [Finset.mem_Icc,not_and_or] at hk
  suffices h : 1 ≤ |α-(k : ℝ)| by exact max_eq_right (sub_nonpos.mpr h)
  rcases hk with h | h
  · have h' : (k : ℝ) < (⌊α-1⌋ : ℤ) := by exact_mod_cast not_le.mp h
    have hF := Int.floor_le (α-1)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : ((⌈α+1⌉ : ℤ) : ℝ) < k := by exact_mod_cast not_le.mp h
    have hC := Int.le_ceil (α+1)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The actual positive Fejér lift has exactly the interpolated compact cosine moments. -/
theorem bernsteinPeriodizedMeasure_cosine (d s : ℝ) (μ : Measure BernsteinInterval)
    [IsFiniteMeasure μ] :
    (∫ y : ℝ≥0, cos (2*s*Real.sqrt (y : ℝ)) ∂bernsteinPeriodizedMeasure d μ) =
      ∑' k : ℤ, bernsteinGridHat (k : ℝ) (d*s)*bernsteinCosineMoment μ k := by
  have hfc : Continuous (fun y : ℝ≥0 => cos (2*s*Real.sqrt (y : ℝ))) := by fun_prop
  rw [bernsteinPeriodizedMeasure_integral d μ _ hfc zero_le_one
    (fun _ => by simp only [Real.norm_eq_abs]; exact abs_cos_le_one _)]
  simp_rw [bernsteinRadius_cos, show ∀ m x, (periodizedWeight m x : ℝ) =
    bernsteinFejerWindow (2*π*(bernsteinAngle x+m)) from fun _ _ => rfl,
    bernsteinFejer_cos_periodization, bernsteinAngle_cos]
  obtain ⟨S,hS⟩ := finite_hat_support (d*s)
  have hzero (k : ℤ) (hk : k ∉ S) (v : ℝ) : bernsteinGridHat (k : ℝ) (d*s)*v = 0 := by
    rw [hS k hk,zero_mul]
  simp_rw [tsum_eq_sum (fun k hk => hzero k hk _), bernsteinCosineMoment]
  rw [MeasureTheory.integral_finsetSum
    (f := fun (k : ℤ) (x : BernsteinInterval) => bernsteinGridHat (k : ℝ) (d*s)*cos (k*arccos (1-2*(x : ℝ))))
    S (fun k _ =>
    ((integrable_const (1 : ℝ)).mono' ((by fun_prop :
      Continuous (fun x : BernsteinInterval => cos (k*arccos (1-2*(x : ℝ))))).aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp only [Real.norm_eq_abs]; exact abs_cos_le_one _)).const_mul _)]
  simp only [MeasureTheory.integral_const_mul]

/-- The signed lift of two finite approximation measures, on the entropy scale. -/
noncomputable def bernsteinPeriodizedSigned (d : ℝ) (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : SignedMeasure ℝ≥0 :=
  letI : IsFiniteMeasure (bernsteinPeriodizedMeasure d μ) :=
    ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  letI : IsFiniteMeasure (bernsteinPeriodizedMeasure d ν) :=
    ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  (bernsteinPeriodizedMeasure d μ).toSignedMeasure-(bernsteinPeriodizedMeasure d ν).toSignedMeasure

/-- Both the weighted lift and the signed subtraction preserve the variation budget. -/
theorem bernsteinPeriodizedSigned_variation (d : ℝ) (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (bernsteinPeriodizedSigned d μ ν).totalVariation univ ≤ μ univ+ν univ := by
  let μ' := bernsteinPeriodizedMeasure d μ
  let ν' := bernsteinPeriodizedMeasure d ν
  have hμ' : IsFiniteMeasure μ' := ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  have hν' : IsFiniteMeasure ν' := ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  rw [SignedMeasure.totalVariation_eq_variation]
  change (μ'.toSignedMeasure - ν'.toSignedMeasure).variation univ ≤ _
  have h := VectorMeasure.variation_add_le (μ := μ'.toSignedMeasure) (ν := -ν'.toSignedMeasure) univ
  simpa only [← sub_eq_add_neg, VectorMeasure.variation_neg, Measure.variation_toSignedMeasure,
    Measure.add_apply, MeasurableSet.univ, μ',ν',bernsteinPeriodizedMeasure_mass] using h

/-- All cosine frequencies of the signed lift are exact interpolants of the compact dual moments. -/
theorem bernsteinPeriodizedSigned_cosine (d s : ℝ) (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    realSignedCosineTransform (signedRadiusMeasure (bernsteinPeriodizedSigned d μ ν)) s =
      ∑' k : ℤ, bernsteinGridHat (k : ℝ) (d*s)*(bernsteinCosineMoment μ k-bernsteinCosineMoment ν k) := by
  let μ' := bernsteinPeriodizedMeasure d μ
  let ν' := bernsteinPeriodizedMeasure d ν
  have hμ' : IsFiniteMeasure μ' := ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  have hν' : IsFiniteMeasure ν' := ⟨by rw [bernsteinPeriodizedMeasure_mass]; exact measure_lt_top _ _⟩
  let r (y : ℝ≥0) := cos (s*entropyRadius y)
  have hrc : Continuous r := by unfold r entropyRadius; fun_prop
  have hri (m : Measure ℝ≥0) [IsFiniteMeasure m] : m.toSignedMeasure.Integrable r := by
    change Integrable r m.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const (1 : ℝ)).mono' hrc.aestronglyMeasurable
      (Eventually.of_forall fun y => by simp only [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have he (y : ℝ≥0) : r y = cos (2*s*Real.sqrt (y : ℝ)) := by
    unfold r entropyRadius
    apply congrArg cos
    ring
  rw [realSignedCosineTransform_radius]
  have hn := signedCosineProfile_eq_integral (bernsteinPeriodizedSigned d μ ν) s
  rw [hn]
  change (∫ᵛ y, r y ∂<•(μ'.toSignedMeasure-ν'.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure (hri μ') (hri ν'),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  simp_rw [he]
  rw [bernsteinPeriodizedMeasure_cosine, bernsteinPeriodizedMeasure_cosine]
  obtain ⟨S,hS⟩ := finite_hat_support (d*s)
  have hzero (k : ℤ) (hk : k ∉ S) (v : ℝ) : bernsteinGridHat (k : ℝ) (d*s)*v = 0 := by
    rw [hS k hk,zero_mul]
  simp_rw [tsum_eq_sum (fun k hk => hzero k hk _), mul_sub,Finset.sum_sub_distrib]

run_cmd do
  for declaration in #[``bernsteinPeriodizedMeasure, ``bernsteinPeriodizedMeasure_mass,
      ``bernsteinPeriodizedMeasure_integral, ``bernsteinPeriodizedMeasure_cosine, ``bernsteinPeriodizedSigned_variation,
      ``bernsteinPeriodizedSigned_cosine] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
