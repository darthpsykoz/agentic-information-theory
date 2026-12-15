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

theorem entropyPriorWordMass_integrable {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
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

private theorem entropyPriorLoss_comp_integrable {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (scale a : ℝ) (μ : Measure (Fin d → ℝ≥0)) [IsFiniteMeasure μ] :
    Integrable (fun x => (a-entropyPriorTarget hw scale x)^2) μ := by
  let C := (|a|+|scale| * Real.log (d+1 : ℕ))^2
  refine (integrable_const C).mono' ?_ ?_
  · exact ((continuous_const.sub (entropyPriorTarget_continuous hw scale)).pow 2).measurable.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (a-entropyPriorTarget hw scale x)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    have hH := entropyFiniteShannon_mem (Nat.succ_pos d) (entropyNormalizedAugmentedWeights hw x).val
      (entropyNormalizedAugmentedWeights hw x).property
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [entropyPriorTarget, abs_mul, abs_of_nonneg hH.1]
    exact mul_le_mul_of_nonneg_left hH.2 (abs_nonneg _)

/-- Squared loss is integrable under the actual joint target submeasures. -/
theorem entropyPriorObservationTarget_sq_integrable {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (scale a : ℝ) (μ : Measure (Fin d → ℝ≥0)) [IsFiniteMeasure μ] (v : Fin n → Fin (d+1)) :
    Integrable (fun z => (a-z)^2) (entropyPriorObservationTarget hw scale μ v) := by
  unfold entropyPriorObservationTarget
  have hm : Measurable (fun z : ℝ => (a-z)^2) := by fun_prop
  exact (integrable_map_measure hm.aestronglyMeasurable
      (entropyPriorTarget_continuous hw scale).measurable.aemeasurable).mpr
    ((entropyPriorLoss_comp_integrable hw scale a μ).mono_measure (entropyPriorWordDensity_le hw μ v))

/-- The average normalized loss in the prior experiment is bounded by the
actual worst-case normalized risk of each deterministic estimator. -/
theorem entropyPriorObservationTarget_sq_le_worst {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (scale : ℝ) (μ : Measure (Fin d → ℝ≥0)) [IsProbabilityMeasure μ]
    (estimate : (Fin n → Fin (d+1)) → ℝ) :
    (∑ v, ∫ z, (scale*estimate v-z)^2 ∂entropyPriorObservationTarget hw scale μ v) ≤
      scale^2 * sSup (range (entropyFixedSizeRisk estimate)) := by
  let Z := entropyPriorTarget (d := d) hw scale
  let G (v : Fin n → Fin (d+1)) (x : Fin d → ℝ≥0) :=
    (entropyPriorWordMass hw v x : ℝ)*(scale*estimate v-Z x)^2
  have hg (v : Fin n → Fin (d+1)) : Integrable (G v) μ := by
    refine (entropyPriorLoss_comp_integrable hw scale (scale*estimate v) μ).mono' ?_ ?_
    · exact ((NNReal.continuous_coe.comp (entropyPriorWordMass_continuous hw v)).mul
        ((continuous_const.sub (entropyPriorTarget_continuous hw scale)).pow 2)).measurable.aestronglyMeasurable
    · filter_upwards with x
      change ‖(entropyPriorWordMass hw v x : ℝ)*(scale*estimate v-Z x)^2‖ ≤ (scale*estimate v-Z x)^2
      rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast entropyPriorWordMass_le_one hw v x)
  have he (v : Fin n → Fin (d+1)) : (∫ z, (scale*estimate v-z)^2 ∂entropyPriorObservationTarget hw scale μ v) =
      ∫ x, G v x ∂μ := entropyPriorObservationTarget_integral hw scale μ v _ (by fun_prop)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun v _ => hg v)]
  let C := scale^2 * sSup (range (entropyFixedSizeRisk estimate))
  refine (show (∫ x, ∑ v, G v x ∂μ) ≤ ∫ _ : Fin d → ℝ≥0, C ∂μ from ?_).trans_eq ?_
  · apply integral_mono_of_nonneg (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => by
      unfold G; positivity) (integrable_const C)
    filter_upwards with x
    let P := entropyNormalizedAugmentedWeights hw x
    have hpt : ∑ v, G v x = scale^2 * entropyFixedSizeRisk estimate P := by
      unfold entropyFixedSizeRisk
      rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      unfold G Z entropyPriorTarget
      change (entropyPriorWordMass hw v x : ℝ)*
        (scale*estimate v-scale*entropyFiniteShannon P.val)^2 = _
      rw [entropyPriorWordMass_eq_iid_atom hw]
      change _ = scale^2 * ((entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n).real {v} * _)
      ring
    rw [hpt]
    exact mul_le_mul_of_nonneg_left (entropyFixedSizeRisk_le_worst (Nat.succ_pos d) estimate P) (sq_nonneg _)
  · simp [C]

/-- The finite squared-loss lower bound specialized to the actual normalized
priors and fixed-size observations of the entropy experiment. -/
theorem entropyNormalizedPrior_minimax_sq_lower {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    {scale : ℝ} (hs : 0 < scale) (μ ν : Measure (Fin d → ℝ≥0))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θp θq ε : ℝ) :
    let tailp := μ.real {x | ε < |entropyPriorTarget hw scale x-θp|}
    let tailq := ν.real {x | ε < |entropyPriorTarget hw scale x-θq|}
    let tv := discreteMassTV (fun v : Fin n → Fin (d+1) => ∫ x, (entropyPriorWordMass hw v x : ℝ) ∂μ)
      (fun v => ∫ x, (entropyPriorWordMass hw v x : ℝ) ∂ν)
    (max 0 (|θp-θq|-2*ε))^2/4 * (1-tv-tailp-tailq) ≤
      scale^2 * entropyFixedSizeMinimaxRisk n (d+1) := by
  intro tailp tailq tv
  let p := entropyPriorObservationTarget hw scale μ (n := n)
  let q := entropyPriorObservationTarget hw scale ν (n := n)
  refine entropyFixedSizeMinimaxRisk_ge_of_estimators (sq_pos_of_pos hs) fun estimate => ?_
  have h := entropyFiniteObservation_twoPrior_squared_lower p q
    (entropyPriorObservationTarget_sum_univ hw scale μ) (entropyPriorObservationTarget_sum_univ hw scale ν)
    (fun v => scale*estimate v) θp θq ε
    (fun v => entropyPriorObservationTarget_sq_integrable hw scale _ μ v)
    (fun v => entropyPriorObservationTarget_sq_integrable hw scale _ ν v)
  have hp := entropyPriorObservationTarget_sq_le_worst hw scale μ estimate
  have hq := entropyPriorObservationTarget_sq_le_worst hw scale ν estimate
  have hpTail : ∑ v, (p v).real {z | ε < |z-θp|} = tailp := by
    unfold p tailp
    exact entropyPriorObservationTarget_sum_apply hw scale μ
      (measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hqTail : ∑ v, (q v).real {z | ε < |z-θq|} = tailq := by
    unfold q tailq
    exact entropyPriorObservationTarget_sum_apply hw scale ν
      (measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  dsimp only at h
  rw [hpTail, hqTail] at h
  have hTV : discreteMassTV (fun v => (p v).real univ) (fun v => (q v).real univ) = tv := by
    unfold p q tv
    simp_rw [entropyPriorObservationTarget_univ hw]
  rw [hTV] at h
  linarith only [h, hp, hq]

run_cmd do
  for declaration in #[``entropyPriorWordMass_eq_iid_atom, ``entropyPriorObservationTarget_integral,
      ``entropyPriorWordMass_integrable, ``entropyPriorObservationTarget_sum_univ, ``entropyPriorObservationTarget_sum_apply,
      ``entropyPriorObservationTarget_sq_integrable, ``entropyPriorObservationTarget_sq_le_worst,
      ``entropyNormalizedPrior_minimax_sq_lower] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
