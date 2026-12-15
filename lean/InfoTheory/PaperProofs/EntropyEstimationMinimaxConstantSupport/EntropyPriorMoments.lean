import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreDiscrepancyTail
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Moment calculations for the common Pareto component and the signed witness priors. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem entropyParetoDensity_measurable : Measurable (paretoPDF 1 4) :=
  (measurable_paretoPDFReal 1 4).ennreal_ofReal

private theorem entropyParetoDensity_eq {x : ℝ} (hx : 1 ≤ x) :
    (paretoPDF 1 4 x).toReal = 4*x^(-5 : ℝ) := by
  rw [paretoPDF_of_le hx, ENNReal.toReal_ofReal (by positivity)]
  norm_num

private theorem entropyParetoIntegrable_shift_cube :
    Integrable (fun x : ℝ => ((x-1).toNNReal : ℝ)^3) (paretoMeasure 1 4) := by
  unfold paretoMeasure
  rw [integrable_withDensity_iff_integrable_smul' entropyParetoDensity_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let F (x : ℝ) := (paretoPDF 1 4 x).toReal * ((x-1).toNNReal : ℝ)^3
  change Integrable F volume
  have hF : Measurable F := entropyParetoDensity_measurable.ennreal_toReal.mul (by fun_prop)
  have hi : IntegrableOn F (Ioi 1) volume := by
    have h := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := 1) (by norm_num)).const_mul 4
    refine h.mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    unfold F
    rw [entropyParetoDensity_eq hx.le, Real.coe_toNNReal _ (sub_nonneg.mpr hx.le),
      Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 4*x^(-5 : ℝ)*x^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (sub_le_self _ zero_le_one) 3) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]
        norm_num
  have hj : IntegrableOn F (Ici 1) volume := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
  refine (hj.integrable_indicator measurableSet_Ici).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ici (1 : ℝ)
  · simp [hx]
  · have hlt : x < 1 := lt_of_not_ge hx
    simp [F, hx, paretoPDF_of_lt hlt]

/-- The common prior component has a finite third moment, enough for both
its weight and its entropy contribution to have finite second moments. -/
theorem entropyHeavyTail_integrable_cube :
    Integrable (fun y : ℝ≥0 => (y : ℝ)^3) entropyHeavyTail := by
  have hf : Measurable (fun x : ℝ => (x-1).toNNReal) := by fun_prop
  unfold entropyHeavyTail
  exact (integrable_map_measure (NNReal.continuous_coe.pow 3).aestronglyMeasurable hf.aemeasurable).mpr
    entropyParetoIntegrable_shift_cube

/-- The exact mean of the heavy-tailed common component is `1/3`. -/
theorem entropyHeavyTail_mean : (∫ y : ℝ≥0, (y : ℝ) ∂entropyHeavyTail) = 1/3 := by
  have hf : Measurable (fun x : ℝ => (x-1).toNNReal) := by fun_prop
  unfold entropyHeavyTail
  rw [integral_map hf.aemeasurable NNReal.continuous_coe.aestronglyMeasurable, paretoMeasure,
    integral_withDensity_eq_integral_toReal_smul entropyParetoDensity_measurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← setIntegral_univ]
  calc
    _ = ∫ x in Ici (1 : ℝ), (paretoPDF 1 4 x).toReal * ((x-1).toNNReal : ℝ) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      intro x hx
      rw [paretoPDF_of_lt (lt_of_not_ge hx.2), ENNReal.toReal_zero, zero_smul]
    _ = ∫ x in Ioi (1 : ℝ), 4*(x^(-4 : ℝ)-x^(-5 : ℝ)) := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 1 < x := hx
      have hx0 : 0 < x := zero_lt_one.trans hx'
      change (paretoPDF 1 4 x).toReal * ((x-1).toNNReal : ℝ) = 4*(x^(-4 : ℝ)-x^(-5 : ℝ))
      rw [entropyParetoDensity_eq hx'.le, Real.coe_toNNReal _ (sub_nonneg.mpr hx'.le)]
      have he : x^(-5 : ℝ)*x = x^(-4 : ℝ) := by
        calc
          _ = x^(-5 : ℝ)*x^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx0]; norm_num
      rw [show 4*x^(-5 : ℝ)*(x-1) = 4*(x^(-5 : ℝ)*x-x^(-5 : ℝ)) by ring, he]
    _ = _ := by
      rw [integral_const_mul,
        integral_sub (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
          (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)),
        integral_Ioi_rpow_of_lt (by norm_num) (by norm_num), integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num

private theorem entropyPrior_abs_mulLog_sq_le (y : ℝ≥0) :
    ((y : ℝ)*Real.log y)^2 ≤ 4*(1+(y : ℝ)^3) := by
  rcases le_total (y : ℝ) 1 with hy | hy
  · by_cases h0 : (y : ℝ) = 0
    · simp [h0]
    · have hyp : 0 < (y : ℝ) := lt_of_le_of_ne y.coe_nonneg (Ne.symm h0)
      have hlog := Real.abs_log_mul_self_lt (y : ℝ) hyp hy
      rw [mul_comm] at hlog
      have hs := pow_le_pow_left₀ (abs_nonneg _) hlog.le 2
      rw [sq_abs] at hs
      nlinarith [show 0 ≤ (y : ℝ)^3 by positivity]
  · have hyp : 0 < (y : ℝ) := zero_lt_one.trans_le hy
    have hr : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr hyp
    have hl : Real.log (y : ℝ) ≤ 2*Real.sqrt (y : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hr
      rw [Real.log_sqrt hyp.le] at h
      linarith
    have hs := pow_le_pow_left₀ (Real.log_nonneg hy) hl 2
    have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg (y : ℝ))
    rw [mul_pow, Real.sq_sqrt hyp.le] at hs'
    nlinarith only [hs', show 0 ≤ (y : ℝ)^3 by positivity]

/-- A finite third moment controls the second moments of `Y` and `Y log Y`. -/
theorem entropyPrior_memLp_of_integrable_cube (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h : Integrable (fun y : ℝ≥0 => (y : ℝ)^3) μ) :
    MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 μ ∧ MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 μ := by
  have hi := (integrable_const (1 : ℝ)).add h
  refine ⟨(memLp_two_iff_integrable_sq NNReal.continuous_coe.aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq (Real.continuous_mul_log.comp NNReal.continuous_coe).aestronglyMeasurable).mpr ?_⟩
  · apply hi.mono' (NNReal.continuous_coe.pow 2).aestronglyMeasurable
    filter_upwards with y
    change ‖(y : ℝ)^2‖ ≤ 1+(y : ℝ)^3
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (y : ℝ) 1 with hy | hy
    · have h := pow_le_one₀ (NNReal.coe_nonneg y) hy (n := 2)
      linarith [show 0 ≤ (y : ℝ)^3 by positivity]
    · have h := mul_le_mul_of_nonneg_right hy (sq_nonneg (y : ℝ))
      nlinarith
  · apply (hi.const_mul 4).mono'
      ((Real.continuous_mul_log.comp NNReal.continuous_coe).pow 2).aestronglyMeasurable
    filter_upwards with y
    change ‖((y : ℝ)*Real.log y)^2‖ ≤ 4*(1+(y : ℝ)^3)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact entropyPrior_abs_mulLog_sq_le y

/-- Shared heavy-tail and residual atom in the manuscript's two priors. -/
noncomputable def entropyWitnessPriorCommon (σ : SignedMeasure ℝ≥0) (η : ℝ≥0) : Measure ℝ≥0 :=
  η • entropyHeavyTail + (1-σ.totalVariation.real univ-(η : ℝ)).toNNReal • Measure.dirac 0

/-- Plus and minus probability candidates, formed from the signed witness's actual Jordan parts. -/
noncomputable def entropyWitnessPriorPair (σ : SignedMeasure ℝ≥0) (η : ℝ≥0) :
    Measure ℝ≥0 × Measure ℝ≥0 :=
  ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + entropyWitnessPriorCommon σ η,
    (2 : ℝ≥0) • σ.toJordanDecomposition.negPart + entropyWitnessPriorCommon σ η)

/-- The prior pair is normalized under the spectral mass cancellation and the variation budget. -/
theorem entropyWitnessPriorPair_probability (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    (hzero : poissonWitnessTransform σ 0 = 0)
    (hη : σ.totalVariation.real univ + (η : ℝ) ≤ 1) :
    IsProbabilityMeasure (entropyWitnessPriorPair σ η).1 ∧
      IsProbabilityMeasure (entropyWitnessPriorPair σ η).2 :=
  entropyWitnessPriors_probability σ hzero η hη

private theorem entropyWitnessPriorCommon_integrable (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    {F : ℝ≥0 → ℝ} (hρ : Integrable F entropyHeavyTail) :
    Integrable F (entropyWitnessPriorCommon σ η) := by
  unfold entropyWitnessPriorCommon
  exact hρ.smul_measure_nnreal.add_measure (integrable_dirac (by finiteness)).smul_measure_nnreal

private theorem entropyWitnessPrior_integrable (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    (ξ : Measure ℝ≥0) {F : ℝ≥0 → ℝ} (hξ : Integrable F ξ) (hρ : Integrable F entropyHeavyTail) :
    Integrable F ((2 : ℝ≥0) • ξ + entropyWitnessPriorCommon σ η) :=
  hξ.smul_measure_nnreal.add_measure (entropyWitnessPriorCommon_integrable σ η hρ)

/-- The two actual priors inherit square integrability of both functions used
in the concentration step from absolute moments of the smooth witness. -/
theorem entropyWitnessPriorPair_memLp (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    [IsProbabilityMeasure (entropyWitnessPriorPair σ η).1]
    [IsProbabilityMeasure (entropyWitnessPriorPair σ η).2]
    (hσ : Integrable (fun y : ℝ≥0 => (y : ℝ)^3) σ.totalVariation) :
    (MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 (entropyWitnessPriorPair σ η).1 ∧
      MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 (entropyWitnessPriorPair σ η).1) ∧
    (MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 (entropyWitnessPriorPair σ η).2 ∧
      MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 (entropyWitnessPriorPair σ η).2) := by
  have hp := hσ.mono_measure (show σ.toJordanDecomposition.posPart ≤ σ.totalVariation from
    Measure.le_add_right le_rfl)
  have hq := hσ.mono_measure (show σ.toJordanDecomposition.negPart ≤ σ.totalVariation from
    Measure.le_add_left le_rfl)
  exact ⟨entropyPrior_memLp_of_integrable_cube _ (entropyWitnessPrior_integrable σ η _ hp entropyHeavyTail_integrable_cube),
    entropyPrior_memLp_of_integrable_cube _ (entropyWitnessPrior_integrable σ η _ hq entropyHeavyTail_integrable_cube)⟩

/-- The shared component cancels exactly when testing the plus and minus priors. -/
theorem entropyWitnessPriorPair_integral_sub (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    (F : ℝ≥0 → ℝ) (hF : Integrable F σ.totalVariation) (hρ : Integrable F entropyHeavyTail) :
    (∫ y, F y ∂(entropyWitnessPriorPair σ η).1) - (∫ y, F y ∂(entropyWitnessPriorPair σ η).2) =
      2*((∫ y, F y ∂σ.toJordanDecomposition.posPart)-(∫ y, F y ∂σ.toJordanDecomposition.negPart)) := by
  have hp := hF.mono_measure (show σ.toJordanDecomposition.posPart ≤ σ.totalVariation from
    Measure.le_add_right le_rfl)
  have hq := hF.mono_measure (show σ.toJordanDecomposition.negPart ≤ σ.totalVariation from
    Measure.le_add_left le_rfl)
  have hc := entropyWitnessPriorCommon_integrable σ η hρ
  unfold entropyWitnessPriorPair
  rw [integral_add_measure hp.smul_measure_nnreal hc, integral_add_measure hq.smul_measure_nnreal hc,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  push_cast
  simp only [two_smul]
  ring

/-- Both priors have the manuscript's common mean when the witness's first signed moment vanishes. -/
theorem entropyWitnessPriorPair_mean (σ : SignedMeasure ℝ≥0) (η : ℝ≥0)
    (hF : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation)
    (hcanc : (∫ y : ℝ≥0, (y : ℝ) ∂σ.toJordanDecomposition.posPart) =
      (∫ y : ℝ≥0, (y : ℝ) ∂σ.toJordanDecomposition.negPart)) :
    let m := (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation)+(η : ℝ)/3
    (∫ y : ℝ≥0, (y : ℝ) ∂(entropyWitnessPriorPair σ η).1) = m ∧
      (∫ y : ℝ≥0, (y : ℝ) ∂(entropyWitnessPriorPair σ η).2) = m := by
  intro m
  let F : ℝ≥0 → ℝ := fun y => y
  have hp := hF.mono_measure (show σ.toJordanDecomposition.posPart ≤ σ.totalVariation from
    Measure.le_add_right le_rfl)
  have hq := hF.mono_measure (show σ.toJordanDecomposition.negPart ≤ σ.totalVariation from
    Measure.le_add_left le_rfl)
  have hρ : Integrable F entropyHeavyTail :=
    (entropyPrior_memLp_of_integrable_cube _ entropyHeavyTail_integrable_cube).1.integrable (by norm_num)
  have hd : Integrable F (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hc := entropyWitnessPriorCommon_integrable σ η hρ
  have hc' : (∫ y, F y ∂entropyWitnessPriorCommon σ η) = (η : ℝ)/3 := by
    unfold entropyWitnessPriorCommon
    rw [integral_add_measure hρ.smul_measure_nnreal hd.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
    change (η : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂entropyHeavyTail)+_ * 0 = _
    rw [entropyHeavyTail_mean]
    ring
  have he : (∫ y, F y ∂σ.totalVariation) =
      (∫ y, F y ∂σ.toJordanDecomposition.posPart)+(∫ y, F y ∂σ.toJordanDecomposition.negPart) := by
    rw [SignedMeasure.totalVariation, integral_add_measure hp hq]
  change (∫ y, F y ∂(entropyWitnessPriorPair σ η).1) = m ∧
    (∫ y, F y ∂(entropyWitnessPriorPair σ η).2) = m
  have hm : m = (∫ y, F y ∂σ.totalVariation)+(η : ℝ)/3 := rfl
  constructor
  · unfold entropyWitnessPriorPair
    rw [integral_add_measure hp.smul_measure_nnreal hc, integral_smul_nnreal_measure, hc', hm, he]
    change 2*(∫ y, F y ∂σ.toJordanDecomposition.posPart)+(η : ℝ)/3 = _
    change (∫ y, F y ∂σ.toJordanDecomposition.posPart) =
      (∫ y, F y ∂σ.toJordanDecomposition.negPart) at hcanc
    linarith
  · unfold entropyWitnessPriorPair
    rw [integral_add_measure hq.smul_measure_nnreal hc, integral_smul_nnreal_measure, hc', hm, he]
    change 2*(∫ y, F y ∂σ.toJordanDecomposition.negPart)+(η : ℝ)/3 = _
    change (∫ y, F y ∂σ.toJordanDecomposition.posPart) =
      (∫ y, F y ∂σ.toJordanDecomposition.negPart) at hcanc
    linarith

run_cmd do
  for declaration in #[``entropyHeavyTail_integrable_cube, ``entropyHeavyTail_mean,
      ``entropyPrior_memLp_of_integrable_cube, ``entropyWitnessPriorPair_probability,
      ``entropyWitnessPriorPair_memLp, ``entropyWitnessPriorPair_integral_sub,
      ``entropyWitnessPriorPair_mean] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
