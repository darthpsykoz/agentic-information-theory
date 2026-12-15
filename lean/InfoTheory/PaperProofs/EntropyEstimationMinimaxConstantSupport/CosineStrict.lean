import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineWitnessApproximation

/-! Opening the unit gap and both budgets in the finite-budget cosine dual. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Shrinking both mass and radius by the same factor scales the objective
by its cube. The closed spectral gap removes the extra interval of integration. -/
theorem realCosineTail_shrink (ν : SignedMeasure ℝ)
    (hgap : ∀ s : ℝ, |s| ≤ 1 → realSignedCosineTransform ν s = 0)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    realCosineTail (c • dilateSignedMeasure ν c) 1 = c^3 * realCosineTail ν 1 := by
  have he : realCosineTail ν c = realCosineTail ν 1 := by
    unfold realCosineTail
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : 1 < s
    · rw [indicator_of_mem (mem_Ioi.mpr (hc'.trans_lt hs)), indicator_of_mem (mem_Ioi.mpr hs)]
    rw [indicator_of_notMem (show s ∉ Ioi (1 : ℝ) from hs)]
    by_cases hsc : c < s
    · rw [indicator_of_mem (mem_Ioi.mpr hsc), hgap s (by
        rw [abs_of_pos (hc.trans hsc)]
        exact le_of_not_gt hs), zero_mul]
    exact indicator_of_notMem (show s ∉ Ioi c from hsc) _
  have hscale (μ : SignedMeasure ℝ) : realCosineTail (c • μ) 1 = c * realCosineTail μ 1 := by
    unfold realCosineTail realSignedCosineTransform
    simp_rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [hscale, realCosineTail_dilate ν hc zero_lt_one, mul_one, he]
  ring

/-- Strictification for Appendix B. Every closed-budget witness admits
arbitrarily close strict witnesses with a gap strictly wider than the unit interval. -/
theorem exists_strictCosineWitness_near (ν : SignedMeasure ℝ)
    (heven : ν.map (fun r => -r) = ν)
    (hgap : ∀ s : ℝ, |s| ≤ 1 → realSignedCosineTransform ν s = 0)
    (hn : ν.totalVariation univ ≤ 1)
    (hi : Integrable (fun r : ℝ => r^2) ν.totalVariation)
    {a η : ℝ} (ha : 0 < a) (hm : (∫ r : ℝ, r^2 ∂ν.totalVariation) ≤ 4*a) (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ, ∃ b : ℝ, 1 < b ∧ τ.map (fun r => -r) = τ ∧
      (∀ s : ℝ, |s| ≤ b → realSignedCosineTransform τ s = 0) ∧
      τ.totalVariation univ < 1 ∧ Integrable (fun r : ℝ => r^2) τ.totalVariation ∧
      (∫ r : ℝ, r^2 ∂τ.totalVariation) < 4*a ∧
      |realCosineTail τ 1-realCosineTail ν 1| < η := by
  have hcont : Continuous (fun c : ℝ => c^3 * realCosineTail ν 1) := by fun_prop
  have ht : Tendsto (fun c : ℝ => c^3 * realCosineTail ν 1) (𝓝[<] 1)
      (𝓝 (realCosineTail ν 1)) := by
    simpa only [one_pow, one_mul] using
      (hcont.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  obtain ⟨c,⟨hc,hc'⟩,hclose⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).and
      (ht.eventually (Metric.ball_mem_nhds _ hη))).exists
  have hf : Measurable (fun r : ℝ => c*r) := by fun_prop
  have hv : (dilateSignedMeasure ν c).totalVariation =
      Measure.map (fun r => c*r) ν.totalVariation := by
    apply Measure.eq_of_le_of_measure_univ_eq
    · simp only [SignedMeasure.totalVariation_eq_variation, dilateSignedMeasure]
      exact VectorMeasure.variation_map_le
    rw [dilateSignedMeasure_totalVariation ν hc.ne', Measure.map_apply hf MeasurableSet.univ,
      preimage_univ]
  have hvar : (c • dilateSignedMeasure ν c).totalVariation =
      ‖c‖₊ • Measure.map (fun r => c*r) ν.totalVariation := by
    rw [← hv, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
      SignedMeasure.totalVariation_eq_variation]
  have hsq : Continuous (fun r : ℝ => r^2) := by fun_prop
  refine ⟨c • dilateSignedMeasure ν c, c⁻¹, (one_lt_inv₀ hc).mpr hc', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [VectorMeasure.map_smul, dilateSignedMeasure_even ν c heven]
  · intro s hs
    have hsc : |s*c| ≤ 1 := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_right hs hc.le).trans_eq (inv_mul_cancel₀ hc.ne')
    unfold realSignedCosineTransform
    rw [VectorMeasure.integral_smul_vectorMeasure]
    change c • realSignedCosineTransform (dilateSignedMeasure ν c) s = 0
    rw [realSignedCosineTransform_dilate, hgap _ hsc, smul_zero]
  · rw [hvar, Measure.coe_nnreal_smul_apply, Measure.map_apply hf MeasurableSet.univ, preimage_univ]
    refine (mul_le_of_le_one_right zero_le hn).trans_lt (ENNReal.coe_lt_one_iff.mpr ?_)
    change ‖c‖ < 1
    rwa [Real.norm_of_nonneg hc.le]
  · rw [hvar]
    apply Integrable.smul_measure_nnreal
    apply (integrable_map_measure hsq.aestronglyMeasurable hf.aemeasurable).2
    simpa only [Function.comp_def, mul_pow] using hi.const_mul (c^2)
  · rw [hvar, integral_smul_nnreal_measure, integral_map_of_stronglyMeasurable hf
      hsq.stronglyMeasurable]
    change ‖c‖ * (∫ r : ℝ, (c*r)^2 ∂ν.totalVariation) < 4*a
    simp_rw [Real.norm_of_nonneg hc.le, mul_pow, integral_const_mul]
    rw [← mul_assoc, ← pow_succ' c 2]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c^3)).trans_lt
      (mul_lt_of_lt_one_left (by positivity) (pow_lt_one₀ hc.le hc' (by decide)))
  · rw [realCosineTail_shrink ν hgap hc hc'.le]
    simpa only [Metric.mem_ball, Real.dist_eq] using hclose

/-- Appendix B, smooth cosine approximation of an arbitrary finite-budget
witness, including equality in both budgets and a gap of exactly one. -/
theorem exists_smoothCosineWitness_near (ν : SignedMeasure ℝ)
    (heven : ν.map (fun r => -r) = ν)
    (hgap : ∀ s : ℝ, |s| ≤ 1 → realSignedCosineTransform ν s = 0)
    (hn : ν.totalVariation univ ≤ 1)
    (hi : Integrable (fun r : ℝ => r^2) ν.totalVariation)
    {a η : ℝ} (ha : 0 < a) (hm : (∫ r : ℝ, r^2 ∂ν.totalVariation) ≤ 4*a) (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ, ∃ L U : ℝ,
      1 < L ∧ L < U ∧ τ.map (fun r => -r) = τ ∧ τ.totalVariation univ < 1 ∧
      Integrable (fun r : ℝ => r^2) τ.totalVariation ∧ (∫ r : ℝ, r^2 ∂τ.totalVariation) < 4*a ∧
      ContDiff ℝ ∞ (realSignedCosineTransform τ) ∧
      (∀ s, |s| ≤ L → realSignedCosineTransform τ s = 0) ∧
      (∀ s, U < |s| → realSignedCosineTransform τ s = 0) ∧
      |realCosineTail τ 1-realCosineTail ν 1| < η := by
  obtain ⟨μ,b,hb,he,hg,hv,hi',hm',hμ⟩ :=
    exists_strictCosineWitness_near ν heven hgap hn hi ha hm (half_pos hη)
  obtain ⟨τ,L,U,hL,hU,hτe,hτv,hτi,hτm,hsm,hlo,hhi,hτ⟩ :=
    exists_smoothCosineWitness_near_strict μ he hb hg hv hi' hm' (half_pos hη)
  refine ⟨τ,L,U,hL,hU,hτe,hτv,hτi,hτm,hsm,hlo,hhi,?_⟩
  exact (abs_sub_le _ (realCosineTail μ 1) _).trans_lt
    ((add_lt_add hτ hμ).trans_eq (add_halves η))

run_cmd do
  for declaration in #[``realCosineTail_shrink, ``exists_strictCosineWitness_near,
      ``exists_smoothCosineWitness_near] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
