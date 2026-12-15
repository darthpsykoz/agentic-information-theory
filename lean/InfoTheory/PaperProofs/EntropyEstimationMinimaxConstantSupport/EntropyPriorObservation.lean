import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NormalizedEntropyPrior
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleSeparation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual joint target and fixed word under the normalized entropy prior. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Likelihood of the actual fixed-size word under the normalized prior coordinates. -/
noncomputable def entropyPriorWordMass {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (v : Fin n → Fin (d+1)) (x : Fin d → ℝ≥0) : ℝ≥0 :=
  ∏ j, (entropyNormalizedAugmentedWeights hw x).val (v j)

theorem entropyPriorWordMass_continuous {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (v : Fin n → Fin (d+1)) : Continuous (entropyPriorWordMass hw v) := by
  unfold entropyPriorWordMass
  exact continuous_finsetProd _ fun j _ => entropyNormalizedAugmentedWeights_continuous hw (v j)

/-- The likelihood is the singleton mass of the actual i.i.d. sample. -/
theorem entropyPriorWordMass_eq_iid_atom {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (v : Fin n → Fin (d+1)) (x : Fin d → ℝ≥0) :
    let P := entropyNormalizedAugmentedWeights hw x
    (entropyPriorWordMass hw v x : ℝ) =
      (entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n).real {v} := by
  intro P
  rw [measureReal_def, entropyIidWordMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [entropyAlphabetMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, ENNReal.coe_toReal, entropyPriorWordMass, NNReal.coe_prod, P]

theorem entropyPriorWordMass_le_one {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (v : Fin n → Fin (d+1)) (x : Fin d → ℝ≥0) : entropyPriorWordMass hw v x ≤ 1 := by
  let P := entropyNormalizedAugmentedWeights hw x
  have h := entropyPriorWordMass_eq_iid_atom hw v x
  have hpr : (entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n).real {v} ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact_mod_cast h.trans_le hpr

/-- The scaled Shannon entropy in the lower-bound experiment. -/
noncomputable def entropyPriorTarget {d : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (x : Fin d → ℝ≥0) : ℝ :=
  scale * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val

theorem entropyPriorTarget_continuous {d : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ) :
    Continuous (entropyPriorTarget (d := d) hw scale) :=
  continuous_const.mul (entropyNormalizedAugmentedShannon_continuous hw)

/-- Joint submeasure of the scaled entropy and a given fixed-size observed word. -/
noncomputable def entropyPriorObservationTarget {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) (v : Fin n → Fin (d+1)) : Measure ℝ :=
  (μ.withDensity (fun x => (entropyPriorWordMass hw v x : ℝ≥0∞))).map (entropyPriorTarget hw scale)

private theorem entropyPriorWordDensity_le {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure (Fin d → ℝ≥0)) (v : Fin n → Fin (d+1)) :
    μ.withDensity (fun x => (entropyPriorWordMass hw v x : ℝ≥0∞)) ≤ μ := by
  calc
    _ ≤ μ.withDensity (fun _ => 1) := withDensity_mono (Eventually.of_forall fun x => by
      change (entropyPriorWordMass hw v x : ℝ≥0∞) ≤ 1
      exact_mod_cast entropyPriorWordMass_le_one hw v x)
    _ = μ := withDensity_one

instance entropyPriorObservationTarget_finite {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) [IsFiniteMeasure μ] (v : Fin n → Fin (d+1)) :
    IsFiniteMeasure (entropyPriorObservationTarget hw scale μ v) := by
  unfold entropyPriorObservationTarget
  letI := isFiniteMeasure_of_le μ (entropyPriorWordDensity_le hw μ v)
  infer_instance

/-- Integrating a target statistic against the joint submeasure weights it by
the genuine i.i.d. likelihood under the prior. -/
theorem entropyPriorObservationTarget_integral {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) (v : Fin n → Fin (d+1)) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z, F z ∂entropyPriorObservationTarget hw scale μ v) =
      ∫ x, (entropyPriorWordMass hw v x : ℝ)*F (entropyPriorTarget hw scale x) ∂μ := by
  rw [entropyPriorObservationTarget,
    integral_map (entropyPriorTarget_continuous hw scale).measurable.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (entropyPriorWordMass_continuous hw v).measurable]
  rfl

/-- The observation marginal is the actual mixture of i.i.d. likelihoods. -/
theorem entropyPriorObservationTarget_univ {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) (v : Fin n → Fin (d+1)) :
    (entropyPriorObservationTarget hw scale μ v).real univ = ∫ x, (entropyPriorWordMass hw v x : ℝ) ∂μ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    entropyPriorObservationTarget_integral hw scale μ v (fun _ => 1) measurable_const

private theorem entropyPriorWordMass_sum {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (x : Fin d → ℝ≥0) : ∑ v : Fin n → Fin (d+1), (entropyPriorWordMass hw v x : ℝ) = 1 := by
  let P := entropyNormalizedAugmentedWeights hw x
  simp_rw [entropyPriorWordMass_eq_iid_atom hw]
  change (∑ v, (entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n).real {v}) = 1
  have h := integral_fintype (μ := entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n)
    (integrable_const (1 : ℝ))
  simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] using h.symm

private theorem entropyPriorWordMass_integrable {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure (Fin d → ℝ≥0)) [IsFiniteMeasure μ] (v : Fin n → Fin (d+1)) :
    Integrable (fun x => (entropyPriorWordMass hw v x : ℝ)) μ :=
  (integrable_const (1 : ℝ)).mono'
    (NNReal.continuous_coe.comp (entropyPriorWordMass_continuous hw v)).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (entropyPriorWordMass hw v x).coe_nonneg]
      exact_mod_cast entropyPriorWordMass_le_one hw v x)

/-- The target submeasures sum to mass one across all fixed-size words. -/
theorem entropyPriorObservationTarget_sum_univ {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) [IsProbabilityMeasure μ] :
    ∑ v : Fin n → Fin (d+1), (entropyPriorObservationTarget hw scale μ v).real univ = 1 := by
  simp_rw [entropyPriorObservationTarget_univ hw]
  rw [← integral_finsetSum _ (fun v _ => entropyPriorWordMass_integrable hw μ v)]
  simp only [entropyPriorWordMass_sum hw, integral_const, probReal_univ, one_smul]

/-- Summing a target event over observations recovers its actual probability under the prior. -/
theorem entropyPriorObservationTarget_sum_apply {d n : ℕ} {w : ℝ≥0} (hw : 0 < w) (scale : ℝ)
    (μ : Measure (Fin d → ℝ≥0)) [IsFiniteMeasure μ] {s : Set ℝ} (hs : MeasurableSet s) :
    ∑ v : Fin n → Fin (d+1), (entropyPriorObservationTarget hw scale μ v).real s =
      μ.real ((entropyPriorTarget hw scale) ⁻¹' s) := by
  have hF : Measurable (s.indicator (fun _ : ℝ => (1 : ℝ))) := measurable_const.indicator hs
  have hterm (v : Fin n → Fin (d+1)) : (entropyPriorObservationTarget hw scale μ v).real s =
      ∫ x, (entropyPriorWordMass hw v x : ℝ) * s.indicator (fun _ => 1) (entropyPriorTarget hw scale x) ∂μ := by
    rw [← integral_indicator_one (μ := entropyPriorObservationTarget hw scale μ v) hs]
    exact entropyPriorObservationTarget_integral hw scale μ v _ hF
  simp_rw [hterm]
  have he (v : Fin n → Fin (d+1)) (x : Fin d → ℝ≥0) :
      (entropyPriorWordMass hw v x : ℝ) * s.indicator (fun _ => 1) (entropyPriorTarget hw scale x) =
      ((entropyPriorTarget hw scale) ⁻¹' s).indicator (fun x => (entropyPriorWordMass hw v x : ℝ)) x := by
    by_cases hx : entropyPriorTarget hw scale x ∈ s
    · simp [hx, Set.mem_preimage]
    · simp [hx, Set.mem_preimage]
  simp_rw [he]
  set t := entropyPriorTarget hw scale ⁻¹' s
  have ht : MeasurableSet t := (entropyPriorTarget_continuous hw scale).measurable hs
  rw [← integral_finsetSum _ (fun v _ => (entropyPriorWordMass_integrable hw μ v).indicator ht),
    ← integral_indicator_one ht]
  congr 1
  funext x
  by_cases hx : x ∈ t
  · simp [Set.indicator_of_mem hx, entropyPriorWordMass_sum hw]
  · simp [Set.indicator_of_notMem hx]

run_cmd do
  for declaration in #[``entropyPriorWordMass_eq_iid_atom, ``entropyPriorObservationTarget_integral,
      ``entropyPriorObservationTarget_sum_univ, ``entropyPriorObservationTarget_sum_apply] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
