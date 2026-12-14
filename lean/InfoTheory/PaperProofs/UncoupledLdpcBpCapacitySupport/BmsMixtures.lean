import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsDegradation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Branch-revealed convex mixtures of general binary observations. -/

open MeasureTheory ProbabilityTheory ENNReal Filter Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {I : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]

/-- Each branch injection into the disjoint union is measurable. -/
theorem measurable_branch (i : I) : Measurable (Sigma.mk i : Y i → Sigma Y) :=
  Measurable.of_le_map (iInf_le _ i)

/-- A function on the disjoint union is measurable if it is measurable on each branch. -/
theorem measurable_from_branches {X : Type*} [MeasurableSpace X] {f : Sigma Y → X}
    (hf : ∀ i, Measurable (fun y : Y i => f ⟨i, y⟩)) : Measurable f := by
  rw [measurable_iff_le_map]
  change _ ≤ (⨅ i, (inferInstance : MeasurableSpace (Y i)).map (Sigma.mk i)).map f
  rw [MeasurableSpace.map_iInf, le_iInf_iff]
  intro i
  rw [MeasurableSpace.map_comp]
  exact (hf i).le_map

/-- The weighted law on the disjoint union reveals the selected branch. -/
private noncomputable def branchLaw (w : I → ℝ≥0∞) (μ : (i : I) → Measure (Y i)) :
    Measure (Sigma Y) :=
  Measure.sum fun i => w i • (μ i).map (Sigma.mk i)

private theorem branchLaw_univ [Fintype I] (w : I → ℝ≥0∞) (μ : (i : I) → Measure (Y i))
    (hp : ∀ i, IsProbabilityMeasure (μ i)) :
    branchLaw w μ Set.univ = ∑ i, w i := by
  rw [branchLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply sum_congr rfl
  intro i _
  let _ : IsProbabilityMeasure (μ i) := hp i
  rw [smul_apply, Measure.map_apply (measurable_branch i) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]

/-- A finite mixture whose output includes its channel index. -/
noncomputable def mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) : BinaryObservation (Sigma Y) where
  plus := branchLaw w fun i => (a i).plus
  minus := branchLaw w fun i => (a i).minus
  plus_probability := ⟨(branchLaw_univ w _ (fun _ => inferInstance)).trans hw⟩
  minus_probability := ⟨(branchLaw_univ w _ (fun _ => inferInstance)).trans hw⟩

/-- The fair-output law has the same weights as both conditional mixtures. -/
theorem outputLaw_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture a w hw).outputLaw = branchLaw w fun i => (a i).outputLaw := by
  ext s hs
  change ((2 : ℝ≥0∞)⁻¹ • (branchLaw w (fun i => (a i).plus) +
    branchLaw w (fun i => (a i).minus))) s = _
  simp only [smul_apply, add_apply, branchLaw, Measure.sum_apply _ hs, tsum_fintype, outputLaw,
     Measure.map_apply (measurable_branch _) hs, smul_eq_mul]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem branchLaw_withDensity (w : I → ℝ≥0∞) (μ : (i : I) → Measure (Y i))
    {f : Sigma Y → ℝ≥0∞} (hf : Measurable f) :
    (branchLaw w μ).withDensity f =
      branchLaw w fun i => (μ i).withDensity (fun y => f ⟨i, y⟩) := by
  rw [branchLaw, withDensity_sum, branchLaw]
  congr 1
  funext i
  rw [withDensity_smul_measure]
  congr 1
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply (measurable_branch i) hs,
    withDensity_apply _ (measurable_branch i hs), setLIntegral_map hs hf (measurable_branch i)]

/-- The likelihood densities of a revealed branch equal its own densities almost everywhere. -/
theorem density_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    ∀ᵐ z ∂(mixture a w hw).outputLaw,
      (mixture a w hw).plusDensity z = (a z.1).plusDensity z.2 ∧
      (mixture a w hw).minusDensity z = (a z.1).minusDensity z.2 := by
  let p (z : Sigma Y) := (a z.1).plusDensity z.2
  let q (z : Sigma Y) := (a z.1).minusDensity z.2
  have hp : Measurable p := measurable_from_branches (fun i => (a i).measurable_plusDensity)
  have hq : Measurable q := measurable_from_branches (fun i => (a i).measurable_minusDensity)
  have hP : (mixture a w hw).outputLaw.withDensity p = (mixture a w hw).plus := by
    rw [outputLaw_mixture, branchLaw_withDensity _ _ hp]
    change branchLaw w (fun i => (a i).outputLaw.withDensity (a i).plusDensity) = _
    simp only [withDensity_plusDensity, mixture]
  have hQ : (mixture a w hw).outputLaw.withDensity q = (mixture a w hw).minus := by
    rw [outputLaw_mixture, branchLaw_withDensity _ _ hq]
    change branchLaw w (fun i => (a i).outputLaw.withDensity (a i).minusDensity) = _
    simp only [withDensity_minusDensity, mixture]
  have hpr := Measure.rnDeriv_withDensity (mixture a w hw).outputLaw hp
  have hqr := Measure.rnDeriv_withDensity (mixture a w hw).outputLaw hq
  rw [hP] at hpr
  rw [hQ] at hqr
  exact hpr.and hqr

private theorem reliability_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture a w hw).reliability =ᵐ[(mixture a w hw).outputLaw] fun z => (a z.1).reliability z.2 := by
  filter_upwards [density_mixture a w hw] with z hz
  rw [reliability, reliability, posteriorMean, posteriorMean, hz.1, hz.2]

private theorem weight_ne_top [Fintype I] {w : I → ℝ≥0∞} (hw : ∑ i, w i = 1) (i : I) :
    w i ≠ ∞ := by
  have h : w i ≤ 1 := hw ▸ single_le_sum (f := w) (fun _ _ => bot_le) (mem_univ i)
  exact ne_top_of_le_ne_top (by simp) h

private theorem integral_branchLaw [Fintype I] (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (μ : (i : I) → Measure (Y i)) {f : Sigma Y → ℝ} (hf : Measurable f)
    (hfi : ∀ i, Integrable (fun y : Y i => f ⟨i, y⟩) (μ i)) :
    (∫ z, f z ∂branchLaw w μ) = ∑ i, (w i).toReal * ∫ y, f ⟨i, y⟩ ∂μ i := by
  rw [branchLaw, Measure.sum_fintype, integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul,
      integral_map (measurable_branch i).aemeasurable hf.aestronglyMeasurable]
  · intro i _
    apply Integrable.smul_measure _ (weight_ne_top hw i)
    exact (integrable_map_measure hf.aestronglyMeasurable (measurable_branch i).aemeasurable).mpr (hfi i)

/-- The mixture moments are the weighted sums of the component moments. -/
theorem moment_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) (k : ℕ) :
    (mixture a w hw).moment k = ∑ i, (w i).toReal * (a i).moment k := by
  unfold moment
  have h := integral_congr_ae ((reliability_mixture a w hw).mono fun _ hz => congrArg (fun d : ℝ => d^(2 * k)) hz)
  rw [h, outputLaw_mixture]
  exact integral_branchLaw w hw _ (measurable_from_branches (fun i =>
    (a i).measurable_reliability.pow_const _)) (fun i => (a i).integrable_reliability_pow _)

/-- Conditional entropy of a branch-revealed mixture is the weighted component entropy. -/
theorem entropy_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture a w hw).entropy = ∑ i, (w i).toReal * (a i).entropy := by
  unfold entropy
  have h := integral_congr_ae ((reliability_mixture a w hw).mono
    fun _ hz => congrArg (fun d : ℝ => InfoTheory.binaryEntropy ((1 - d) / 2)) hz)
  rw [h, outputLaw_mixture]
  exact integral_branchLaw w hw _ (measurable_from_branches (fun i =>
    measurable_binaryEntropy.comp ((measurable_const.sub (a i).measurable_reliability).div_const 2)))
    (fun i => (a i).integrable_entropyKernel)

/-- The Bhattacharyya parameter of a branch-revealed mixture is the weighted
component parameter. -/
theorem bhattacharyya_mixture [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture a w hw).bhattacharyya = ∑ i, (w i).toReal * (a i).bhattacharyya := by
  unfold bhattacharyya
  have h := integral_congr_ae ((reliability_mixture a w hw).mono
    fun _ hz => congrArg (fun d : ℝ => Real.sqrt (1 - d^2)) hz)
  rw [h, outputLaw_mixture]
  exact integral_branchLaw w hw _ (measurable_from_branches (fun i =>
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((a i).measurable_reliability.pow_const 2))))
    (fun i => (a i).integrable_bhattacharyyaKernel)

/-- The chosen branch may have its own involution. -/
theorem mixture_outputSymmetric [Fintype I] (a : (i : I) → BinaryObservation (Y i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) (ha : ∀ i, (a i).IsOutputSymmetric) :
    (mixture a w hw).IsOutputSymmetric := by
  classical
  choose e he hem using ha
  let f : Sigma Y ≃ᵐ Sigma Y :=
    ⟨Equiv.sigmaCongrRight (fun i => (e i).toEquiv),
      measurable_from_branches (fun i => (measurable_branch i).comp (e i).measurable),
      measurable_from_branches (fun i => (measurable_branch i).comp (e i).symm.measurable)⟩
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i, y⟩
    change Sigma.mk i (e i (e i y)) = Sigma.mk i y
    rw [he i y]
  · change (branchLaw w (fun i => (a i).minus)).map f = branchLaw w (fun i => (a i).plus)
    ext s hs
    rw [Measure.map_apply f.measurable hs, branchLaw, branchLaw,
      Measure.sum_apply _ (f.measurable hs), Measure.sum_apply _ hs]
    congr 1
    funext i
    rw [smul_apply, smul_apply, Measure.map_apply (measurable_branch i) (f.measurable hs),
      Measure.map_apply (measurable_branch i) hs, ← hem i,
      Measure.map_apply (e i).measurable (measurable_branch i hs)]
    rfl

private noncomputable def branchKernel {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : (i : I) → Kernel (Y i) (X i)) : Kernel (Sigma Y) (Sigma X) :=
  ⟨fun z => (κ z.1 z.2).map (Sigma.mk z.1),
   measurable_from_branches (fun i =>
     (Measure.measurable_map _ (measurable_branch i)).comp (κ i).measurable)⟩

private theorem branchKernel_comp_branchLaw {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : (i : I) → Kernel (Y i) (X i)) (w : I → ℝ≥0∞) (μ : (i : I) → Measure (Y i)) :
    branchKernel κ ∘ₘ branchLaw w μ = branchLaw w (fun i => κ i ∘ₘ μ i) := by
  ext s hs
  rw [Measure.bind_apply hs (branchKernel κ).aemeasurable, branchLaw, lintegral_sum_measure,
    branchLaw, Measure.sum_apply _ hs]
  congr 1
  funext i
  rw [lintegral_smul_measure, smul_apply, smul_eq_mul,
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_branch i),
    Measure.map_apply (measurable_branch i) hs,
    Measure.bind_apply (measurable_branch i hs) (κ i).aemeasurable]
  congr 1
  apply lintegral_congr
  intro y
  exact Measure.map_apply (measurable_branch i) hs

/-- Physical degradation of every branch degrades the branch-revealed mixture. -/
theorem mixture_degradesTo [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (a : (i : I) → BinaryObservation (Y i)) (b : (i : I) → BinaryObservation (X i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) (h : ∀ i, (a i).DegradesTo (b i)) :
    (mixture a w hw).DegradesTo (mixture b w hw) := by
  classical
  choose κ hκ hp hm using h
  refine ⟨branchKernel κ, ?_, ?_, ?_⟩
  · constructor
    rintro ⟨i, y⟩
    change IsProbabilityMeasure ((κ i y).map (Sigma.mk i))
    let _ : IsMarkovKernel (κ i) := hκ i
    exact ⟨by rw [Measure.map_apply (measurable_branch i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · change branchKernel κ ∘ₘ branchLaw w (fun i => (a i).plus) = branchLaw w (fun i => (b i).plus)
    rw [branchKernel_comp_branchLaw]
    simp_rw [hp]
  · change branchKernel κ ∘ₘ branchLaw w (fun i => (a i).minus) = branchLaw w (fun i => (b i).minus)
    rw [branchKernel_comp_branchLaw]
    simp_rw [hm]

/-- The real values of normalized finite mixture weights sum to one. -/
theorem sum_weight_toReal [Fintype I] {w : I → ℝ≥0∞} (hw : ∑ i, w i = 1) :
    ∑ i, (w i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => weight_ne_top hw i), hw, ENNReal.toReal_one]

/-- The variable gain is affine in its first branch-revealed argument. -/
theorem variableGain_mixture_left [Fintype I] {W : Type*} [MeasurableSpace W]
    (a : (i : I) → BinaryObservation (Y i)) (b : BinaryObservation W) (hb : b.IsOutputSymmetric)
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture a w hw).variableGain b = ∑ i, (w i).toReal * (a i).variableGain b := by
  have h := hasSum_sum (s := (Finset.univ : Finset I)) (fun i _ =>
    ((a i).hasSum_variableGain b hb).mul_left (w i).toReal)
  refine ((mixture a w hw).hasSum_variableGain b hb).unique (h.congr_fun ?_)
  intro n
  have heq : (∑ i, (w i).toReal * (1 - (a i).moment (n + 1))) =
      1 - (mixture a w hw).moment (n + 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_weight_toReal hw, moment_mixture]
  rw [← heq]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- The variable gain is affine in a branch-revealed symmetric second argument. -/
theorem variableGain_mixture_right [Fintype I] {W : Type*} [MeasurableSpace W]
    (a : BinaryObservation W) (b : (i : I) → BinaryObservation (Y i)) (hb : ∀ i, (b i).IsOutputSymmetric)
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    a.variableGain (mixture b w hw) = ∑ i, (w i).toReal * a.variableGain (b i) := by
  have h := hasSum_sum (s := (Finset.univ : Finset I)) (fun i _ =>
    (a.hasSum_variableGain (b i) (hb i)).mul_left (w i).toReal)
  refine (a.hasSum_variableGain (mixture b w hw) (mixture_outputSymmetric b w hw hb)).unique
    (h.congr_fun ?_)
  intro n
  simp only [moment_mixture, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- If every branch contains the same channel, forgetting the branch recovers it. -/
theorem mixture_constant_degradesTo [Fintype I] {W : Type*} [MeasurableSpace W]
    (a : BinaryObservation W) (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    (mixture (Y := fun _ : I => W) (fun _ => a) w hw).DegradesTo a := by
  let g : (Sigma fun _ : I => W) → W := fun z => z.2
  have hg : Measurable g := measurable_from_branches fun _ => measurable_id
  have h (μ : Measure W) : (branchLaw (Y := fun _ : I => W) w (fun _ => μ)).map g = μ := by
    ext s hs
    rw [Measure.map_apply hg hs, branchLaw, Measure.sum_apply _ (hg hs), tsum_fintype]
    simp_rw [smul_apply, Measure.map_apply (measurable_branch _) (hg hs), smul_eq_mul]
    change ∑ i, w i * μ s = μ s
    rw [← sum_mul, hw, one_mul]
  refine ⟨Kernel.deterministic g hg, inferInstance, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map hg]
    exact h a.plus
  · rw [Measure.deterministic_comp_eq_map hg]
    exact h a.minus

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
