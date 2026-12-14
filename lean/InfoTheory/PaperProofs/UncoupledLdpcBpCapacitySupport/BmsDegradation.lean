import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsEntropyDuality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-! Physical degradation for actual conditional output laws. -/

open MeasureTheory ProbabilityTheory ENNReal Set Filter

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {Y Z U V : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace V]

/-- Keep a measurable function of the observation. -/
noncomputable def mapOutput (a : BinaryObservation Y) (g : Y → Z) (hg : Measurable g) :
    BinaryObservation Z where
  plus := a.plus.map g
  minus := a.minus.map g
  plus_probability := ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩
  minus_probability := ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

theorem outputLaw_mapOutput (a : BinaryObservation Y) (g : Y → Z) (hg : Measurable g) :
    (a.mapOutput g hg).outputLaw = a.outputLaw.map g := by
  change (2 : ℝ≥0∞)⁻¹ • (a.plus.map g + a.minus.map g) =
    ((2 : ℝ≥0∞)⁻¹ • (a.plus + a.minus)).map g
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_add _ _ hg]

private theorem plusDensity_unit_real (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, (a.plusDensity y).toReal ∈ Icc (0 : ℝ) 2 := by
  filter_upwards [a.density_toReal, a.posteriorMean_unit] with y hd hy
  exact ⟨ENNReal.toReal_nonneg, by linarith only [hd.1, hy.2]⟩

private theorem integrable_posterior_test (a : BinaryObservation Y) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : Integrable (fun y => φ (a.plusDensity y).toReal) a.outputLaw := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound (hφ.measurable.comp a.measurable_plusDensity.ennreal_toReal).aestronglyMeasurable C ?_
  exact a.plusDensity_unit_real.mono fun _ hy => hC _ hy

private theorem integral_posterior_map_le (a : BinaryObservation Y) (g : Y → Z) (hg : Measurable g)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hconv : ConvexOn ℝ (Icc (0 : ℝ) 2) φ) :
    (∫ z, φ ((a.mapOutput g hg).plusDensity z).toReal ∂(a.mapOutput g hg).outputLaw) ≤
      ∫ y, φ (a.plusDensity y).toReal ∂a.outputLaw := by
  let b := a.mapOutput g hg
  let μ := a.outputLaw
  let f : Y → ℝ := fun y => (a.plusDensity y).toReal
  let f' : Z → ℝ := fun z => (b.plusDensity z).toReal
  have hmap : b.outputLaw = μ.map g := a.outputLaw_mapOutput g hg
  have hpost : (fun y => f' (g y)) =ᵐ[μ] μ[f | MeasurableSpace.comap g inferInstance] := by
    have h := toReal_rnDeriv_map (g := g) a.plus_absolutelyContinuous hg
    change (fun y => ((a.plus.map g).rnDeriv b.outputLaw (g y)).toReal) =ᵐ[μ] _
    rw [hmap]
    exact h
  have hF : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hφF : Integrable (φ ∘ f) μ := a.integrable_posterior_test hφ
  have hJ := ConvexOn.map_condExp_le hg.comap_le hconv
    (hφ.lowerSemicontinuous.lowerSemicontinuousOn _) a.plusDensity_unit_real isClosed_Icc hF hφF
  have htest : ∀ᵐ y ∂μ, φ (f' (g y)) ≤ μ[φ ∘ f | MeasurableSpace.comap g inferInstance] y := by
    filter_upwards [hpost, hJ] with y hy hj
    rw [hy]
    exact hj
  have hleft : Integrable (fun y => φ (f' (g y))) μ := by
    have hmeas : AEStronglyMeasurable (φ ∘ f') (μ.map g) :=
      (hφ.measurable.comp b.measurable_plusDensity.ennreal_toReal).aestronglyMeasurable
    apply (integrable_map_measure hmeas hg.aemeasurable).mp
    rw [← hmap]
    exact b.integrable_posterior_test hφ
  change (∫ z, φ (f' z) ∂b.outputLaw) ≤ ∫ y, φ (f y) ∂μ
  have hchange : (∫ z, φ (f' z) ∂μ.map g) = ∫ y, φ (f' (g y)) ∂μ :=
    integral_map hg.aemeasurable
      (hφ.measurable.comp b.measurable_plusDensity.ennreal_toReal).aestronglyMeasurable
  rw [hmap, hchange]
  exact (integral_mono_ae hleft integrable_condExp htest).trans_eq (integral_condExp hg.comap_le)

/-- Apply a state-independent Markov kernel to the observation. -/
noncomputable def garble (a : BinaryObservation Y) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    BinaryObservation Z where
  plus := κ ∘ₘ a.plus
  minus := κ ∘ₘ a.minus
  plus_probability := inferInstance
  minus_probability := inferInstance

/-- Physical degradation of the two conditional output laws by the same kernel. -/
def DegradesTo (a : BinaryObservation Y) (b : BinaryObservation Z) : Prop :=
  ∃ κ : Kernel Y Z, IsMarkovKernel κ ∧ κ ∘ₘ a.plus = b.plus ∧ κ ∘ₘ a.minus = b.minus

/-- Joint observation of the original output and a subsequent state-independent draw. -/
private noncomputable def adjoinKernel (a : BinaryObservation Y) (κ : Kernel Y Z) [IsMarkovKernel κ] :
    BinaryObservation (Y × Z) where
  plus := a.plus ⊗ₘ κ
  minus := a.minus ⊗ₘ κ
  plus_probability := inferInstance
  minus_probability := inferInstance

private theorem outputLaw_adjoinKernel (a : BinaryObservation Y) (κ : Kernel Y Z)
    [IsMarkovKernel κ] : (a.adjoinKernel κ).outputLaw = a.outputLaw ⊗ₘ κ := by
  change (2 : ℝ≥0∞)⁻¹ • ((a.plus ⊗ₘ κ) + (a.minus ⊗ₘ κ)) =
    ((2 : ℝ≥0∞)⁻¹ • (a.plus + a.minus)) ⊗ₘ κ
  rw [Measure.compProd_smul_left, Measure.compProd_add_left]

private theorem map_snd_adjoinKernel (a : BinaryObservation Y) (κ : Kernel Y Z)
    [IsMarkovKernel κ] : (a.adjoinKernel κ).mapOutput Prod.snd measurable_snd = a.garble κ := by
  apply eq_of_laws
  · exact Measure.snd_compProd a.plus κ
  · exact Measure.snd_compProd a.minus κ

private theorem integral_posterior_adjoinKernel (a : BinaryObservation Y)
    (κ : Kernel Y Z) [IsMarkovKernel κ] {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ z, φ ((a.adjoinKernel κ).plusDensity z).toReal ∂(a.adjoinKernel κ).outputLaw) =
      ∫ y, φ (a.plusDensity y).toReal ∂a.outputLaw := by
  rw [outputLaw_adjoinKernel, plusDensity, outputLaw_adjoinKernel]
  have hplus := rnDeriv_measure_compProd_left a.plus a.outputLaw κ
  have h := integral_congr_ae (hplus.mono fun z hz => congrArg (fun d : ℝ≥0∞ => φ d.toReal) hz)
  change (∫ z, φ ((a.plus ⊗ₘ κ).rnDeriv (a.outputLaw ⊗ₘ κ) z).toReal ∂(a.outputLaw ⊗ₘ κ)) =
    ∫ y, φ (a.plusDensity y).toReal ∂a.outputLaw
  rw [h]
  let hfst : MeasurePreserving Prod.fst (a.outputLaw ⊗ₘ κ) a.outputLaw :=
    ⟨measurable_fst, Measure.fst_compProd a.outputLaw κ⟩
  calc
    _ = ∫ y, φ (a.plusDensity y).toReal ∂(a.outputLaw ⊗ₘ κ).map Prod.fst :=
      (integral_map measurable_fst.aemeasurable
        (hφ.measurable.comp a.measurable_plusDensity.ennreal_toReal).aestronglyMeasurable).symm
    _ = _ := by rw [hfst.map_eq]

/-- Conditional Jensen for the fair-input posterior after physical degradation. -/
theorem integral_posterior_degrades_le {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) {φ : ℝ → ℝ} (hφ : Continuous φ) (hconv : ConvexOn ℝ (Icc (0 : ℝ) 2) φ) :
    (∫ z, φ (b.plusDensity z).toReal ∂b.outputLaw) ≤
      ∫ y, φ (a.plusDensity y).toReal ∂a.outputLaw := by
  obtain ⟨κ, hk, hp, hm⟩ := hab
  let _ : IsMarkovKernel κ := hk
  have h : a.garble κ = b := eq_of_laws hp hm
  have hJ := integral_posterior_map_le (a.adjoinKernel κ) Prod.snd measurable_snd hφ hconv
  rw [map_snd_adjoinKernel, h, integral_posterior_adjoinKernel a κ hφ] at hJ
  exact hJ

private theorem concaveOn_entropy_test :
    ConcaveOn ℝ (Icc (0 : ℝ) 2) (fun x => Real.binEntropy (x / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hx' : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hy' : y / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have h := Real.strictConcave_binEntropy.concaveOn.2 hx' hy' hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show (s * x + t * y) / 2 = s * (x / 2) + t * (y / 2) by ring]
  exact h

private theorem entropy_eq_binEntropy_integral (a : BinaryObservation Y) :
    a.entropy = (∫ y, Real.binEntropy ((a.plusDensity y).toReal / 2) ∂a.outputLaw) /
      Real.log 2 := by
  rw [a.entropy_eq_binary_posterior, ← integral_div]
  apply integral_congr_ae
  filter_upwards [a.plusDensity_unit_real] with y hy
  exact InfoTheory.Known.binaryEntropy_eq_binEntropy_div (by linarith only [hy.1])
    (by linarith only [hy.2])

/-- Conditional entropy is nondecreasing under physical degradation. -/
theorem entropy_le_of_degradesTo {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) : a.entropy ≤ b.entropy := by
  let φ : ℝ → ℝ := fun x => -(Real.binEntropy (x / 2))
  have hφ : Continuous φ := (Real.binEntropy_continuous.comp (by fun_prop)).neg
  have h := integral_posterior_degrades_le hab hφ concaveOn_entropy_test.neg
  change (∫ z, -Real.binEntropy ((b.plusDensity z).toReal / 2) ∂b.outputLaw) ≤
    ∫ y, -Real.binEntropy ((a.plusDensity y).toReal / 2) ∂a.outputLaw at h
  rw [integral_neg, integral_neg, neg_le_neg_iff] at h
  rw [entropy_eq_binEntropy_integral a, entropy_eq_binEntropy_integral b]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num))

private theorem convexOn_moment_test (k : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) 2) (fun x => (x - 1) ^ (2 * k)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have he : Even (2 * k) := ⟨k, by omega⟩
  have h := (he.convexOn_pow (𝕜 := ℝ)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show s * x + t * y - 1 = s * (x - 1) + t * (y - 1) by linarith only [hst]]
  exact h

private theorem moment_eq_posterior_test (a : BinaryObservation Y) (k : ℕ) :
    a.moment k = ∫ y, ((a.plusDensity y).toReal - 1) ^ (2 * k) ∂a.outputLaw := by
  apply integral_congr_ae
  filter_upwards [a.density_toReal] with y h
  change |a.posteriorMean y| ^ (2 * k) = ((a.plusDensity y).toReal - 1) ^ (2 * k)
  rw [h.1, add_sub_cancel_left, pow_abs, abs_of_nonneg]
  exact (show Even (2 * k) from ⟨k, by omega⟩).pow_nonneg _

/-- Every even posterior moment is nonincreasing under physical degradation. -/
theorem moment_le_of_degradesTo {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) (k : ℕ) : b.moment k ≤ a.moment k := by
  rw [moment_eq_posterior_test b, moment_eq_posterior_test a]
  have hC : Continuous (fun x : ℝ => (x - 1) ^ (2 * k)) := by fun_prop
  have h := integral_posterior_degrades_le (a := a) (b := b)
    (φ := fun x : ℝ => (x - 1) ^ (2 * k)) hab hC (convexOn_moment_test k)
  exact h

private theorem concaveOn_bhattacharyya_test :
    ConcaveOn ℝ (Icc (0 : ℝ) 2) (fun x => Real.sqrt (1 - (x - 1)^2)) := by
  have hsqrt : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    rw [show Real.sqrt = (fun x => x ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
    exact Real.concaveOn_rpow (by norm_num) (by norm_num)
  have h := (convexOn_moment_test 1).neg.add_const 1
  have hinner : ConcaveOn ℝ (Icc (0 : ℝ) 2) (fun x => 1 - (x - 1)^2) := by
    convert h using 1
    funext x
    simp only [mul_one, sub_eq_add_neg]
    exact add_comm _ _
  have hnonneg (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 2) : 0 ≤ 1 - (y - 1)^2 := by
    have ha : |y - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    have hz := pow_le_one₀ (abs_nonneg (y - 1)) ha (n := 2)
    rw [sq_abs] at hz
    exact sub_nonneg.mpr hz
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  exact (hsqrt.2 (hnonneg x hx) (hnonneg y hy) hs ht hst).trans
    (Real.sqrt_le_sqrt (hinner.2 hx hy hs ht hst))

private theorem bhattacharyya_eq_posterior_test (a : BinaryObservation Y) :
    a.bhattacharyya =
      ∫ y, Real.sqrt (1 - ((a.plusDensity y).toReal - 1)^2) ∂a.outputLaw := by
  apply integral_congr_ae
  filter_upwards [a.density_toReal] with y h
  change Real.sqrt (1 - |a.posteriorMean y|^2) = _
  rw [sq_abs, h.1, add_sub_cancel_left]

/-- The Bhattacharyya parameter is nondecreasing under physical degradation. -/
theorem bhattacharyya_le_of_degradesTo {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) : a.bhattacharyya ≤ b.bhattacharyya := by
  let φ : ℝ → ℝ := fun x => -Real.sqrt (1 - (x - 1)^2)
  have hφ : Continuous φ := (Real.continuous_sqrt.comp (by fun_prop)).neg
  have h := integral_posterior_degrades_le hab hφ concaveOn_bhattacharyya_test.neg
  change (∫ z, -Real.sqrt (1 - ((b.plusDensity z).toReal - 1)^2) ∂b.outputLaw) ≤
    ∫ y, -Real.sqrt (1 - ((a.plusDensity y).toReal - 1)^2) ∂a.outputLaw at h
  rw [integral_neg, integral_neg, neg_le_neg_iff, ← bhattacharyya_eq_posterior_test,
    ← bhattacharyya_eq_posterior_test] at h
  exact h

private theorem comp_parallel_prod (μ : Measure Y) [IsProbabilityMeasure μ]
    (ν : Measure Z) [IsProbabilityMeasure ν] (κ : Kernel Y U) [IsMarkovKernel κ]
    (η : Kernel Z V) [IsMarkovKernel η] :
    (κ ∥ₖ η) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (η ∘ₘ ν) := by
  have hc := Kernel.parallelComp_comp_prod (κ := Kernel.const Unit μ)
    (κ' := Kernel.const Unit ν) (η := κ) (η' := η)
  have hconst : Kernel.const Unit μ ×ₖ Kernel.const Unit ν =
      Kernel.const Unit (μ.prod ν) := by
    ext x s hs
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.const_apply, Kernel.const_apply]
  rw [hconst] at hc
  have h := congrArg (fun k : Kernel Unit (U × V) => k ()) hc
  simp only [Kernel.prod_apply, ← Measure.comp_eq_comp_const_apply] at h
  exact h

/-- Independent product of two physical degradations at a variable node. -/
theorem DegradesTo.variableNode {a : BinaryObservation Y} {a' : BinaryObservation U}
    {b : BinaryObservation Z} {b' : BinaryObservation V}
    (ha : a.DegradesTo a') (hb : b.DegradesTo b') :
    (a.variableNode b).DegradesTo (a'.variableNode b') := by
  obtain ⟨κ, hk, hap, ham⟩ := ha
  obtain ⟨η, he, hbp, hbm⟩ := hb
  let _ : IsMarkovKernel κ := hk
  let _ : IsMarkovKernel η := he
  refine ⟨κ ∥ₖ η, inferInstance, ?_, ?_⟩
  · change (κ ∥ₖ η) ∘ₘ (a.plus.prod b.plus) = a'.plus.prod b'.plus
    rw [comp_parallel_prod, hap, hbp]
  · change (κ ∥ₖ η) ∘ₘ (a.minus.prod b.minus) = a'.minus.prod b'.minus
    rw [comp_parallel_prod, ham, hbm]

/-- Independent product of two physical degradations at a check node. -/
theorem DegradesTo.check {a : BinaryObservation Y} {a' : BinaryObservation U}
    {b : BinaryObservation Z} {b' : BinaryObservation V}
    (ha : a.DegradesTo a') (hb : b.DegradesTo b') :
    (a.check b).DegradesTo (a'.check b') := by
  obtain ⟨κ, hk, hap, ham⟩ := ha
  obtain ⟨η, he, hbp, hbm⟩ := hb
  let _ : IsMarkovKernel κ := hk
  let _ : IsMarkovKernel η := he
  refine ⟨κ ∥ₖ η, inferInstance, ?_, ?_⟩
  · change (κ ∥ₖ η) ∘ₘ ((2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.plus + a.minus.prod b.minus)) =
      (2 : ℝ≥0∞)⁻¹ • (a'.plus.prod b'.plus + a'.minus.prod b'.minus)
    rw [Measure.comp_smul, Measure.comp_add, comp_parallel_prod, comp_parallel_prod,
      hap, ham, hbp, hbm]
  · change (κ ∥ₖ η) ∘ₘ ((2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.minus + a.minus.prod b.plus)) =
      (2 : ℝ≥0∞)⁻¹ • (a'.plus.prod b'.minus + a'.minus.prod b'.plus)
    rw [Measure.comp_smul, Measure.comp_add, comp_parallel_prod, comp_parallel_prod,
      hap, ham, hbp, hbm]

/-- Identity is a physical degradation. -/
theorem degradesTo_refl (a : BinaryObservation Y) : a.DegradesTo a := by
  refine ⟨Kernel.id, inferInstance, ?_, ?_⟩
  · rw [Kernel.id, Measure.deterministic_comp_eq_map measurable_id, Measure.map_id]
  · rw [Kernel.id, Measure.deterministic_comp_eq_map measurable_id, Measure.map_id]

/-- Two successive physical degradations compose as Markov kernels. -/
theorem DegradesTo.trans {a : BinaryObservation Y} {b : BinaryObservation Z}
    {c : BinaryObservation U} (hab : a.DegradesTo b) (hbc : b.DegradesTo c) : a.DegradesTo c := by
  obtain ⟨κ, hk, hap, ham⟩ := hab
  obtain ⟨η, he, hbp, hbm⟩ := hbc
  let _ : IsMarkovKernel κ := hk
  let _ : IsMarkovKernel η := he
  refine ⟨η ∘ₖ κ, inferInstance, ?_, ?_⟩
  · rw [← Measure.comp_assoc, hap, hbp]
  · rw [← Measure.comp_assoc, ham, hbm]

/-- Dropping the additional check observation recovers the first channel. -/
theorem variableNode_degradesTo_first (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.variableNode b).DegradesTo a := by
  refine ⟨Kernel.deterministic Prod.fst measurable_fst, inferInstance, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map measurable_fst]
    exact (measurePreserving_fst (μ := a.plus) (ν := b.plus)).map_eq
  · rw [Measure.deterministic_comp_eq_map measurable_fst]
    exact (measurePreserving_fst (μ := a.minus) (ν := b.minus)).map_eq


/-- The same-check-channel entropy comparison used in the one-step descent. -/
theorem gain_sub_gain_le_entropy_drop {a : BinaryObservation Y} {a' : BinaryObservation U}
    (upgrade : a'.DegradesTo a) (b : BinaryObservation Z) :
    a.variableGain b - a'.variableGain b ≤ a.entropy - a'.entropy := by
  have h := entropy_le_of_degradesTo (upgrade.variableNode (degradesTo_refl b))
  unfold variableGain
  linarith only [h]

/-- The variable gain decreases as its first argument is upgraded. -/
theorem variableGain_le_of_degradesTo_left {a : BinaryObservation Y} {a' : BinaryObservation U}
    (ha : a.DegradesTo a') (b : BinaryObservation Z) (hb : b.IsOutputSymmetric) :
    a.variableGain b ≤ a'.variableGain b := by
  have h₁ := a.hasSum_variableGain b hb
  have h₂ := a'.hasSum_variableGain b hb
  rw [← h₁.tsum_eq, ← h₂.tsum_eq]
  exact h₁.summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (moment_le_of_degradesTo ha (n + 1)) _)
        (entropyCoefficient_nonneg n))
      (b.moment_nonneg (n + 1))) h₂.summable

/-- The variable gain increases as its second argument is upgraded. -/
theorem variableGain_le_of_degradesTo_right (a : BinaryObservation Y)
    {b : BinaryObservation Z} {b' : BinaryObservation V} (hb : b.DegradesTo b')
    (h : b.IsOutputSymmetric) (h' : b'.IsOutputSymmetric) :
    a.variableGain b' ≤ a.variableGain b := by
  have h₁ := a.hasSum_variableGain b' h'
  have h₂ := a.hasSum_variableGain b h
  rw [← h₁.tsum_eq, ← h₂.tsum_eq]
  exact h₁.summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (moment_le_of_degradesTo hb (n + 1))
      (mul_nonneg (entropyCoefficient_nonneg n) (sub_nonneg.mpr (a.moment_le_one _)))) h₂.summable

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
