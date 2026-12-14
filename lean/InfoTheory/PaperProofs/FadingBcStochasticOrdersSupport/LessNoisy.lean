import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianDegradation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Data processing for the actual coherent fading receiver kernels. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

abbrev CoherentOutput := ℂ × ℂ

/-- The actual coherent receiver kernel, with the gain and independent circular
noise drawn before forming the observation. -/
noncomputable def fadingReceiverKernel (μ : Measure ℂ) : Kernel ℂ CoherentOutput :=
  ((Kernel.id : Kernel ℂ ℂ) ×ₖ Kernel.const ℂ (μ.prod circularNoise)).map
    (fun p : ℂ × (ℂ × ℂ) => (p.2.1, p.2.1 * p.1 + p.2.2))

instance (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsMarkovKernel (fadingReceiverKernel μ) := by
  unfold fadingReceiverKernel
  apply Kernel.IsMarkovKernel.map
  fun_prop

@[simp]
theorem fadingReceiverKernel_apply (μ : Measure ℂ) [IsProbabilityMeasure μ] (x : ℂ) :
    fadingReceiverKernel μ x = fadingReceiverLaw μ x := by
  have hf : Measurable (fun p : ℂ × (ℂ × ℂ) =>
      (p.2.1, p.2.1 * p.1 + p.2.2)) := by fun_prop
  unfold fadingReceiverKernel fadingReceiverLaw
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- Mutual information of a joint Borel law, represented as KL relative to
the product of its marginals. Extended values are retained. -/
noncomputable def jointInformation {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    (ρ : Measure (U × Y)) : ℝ≥0∞ :=
  klDiv ρ (ρ.fst.prod ρ.snd)

private theorem auxiliary_fst_apply {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (U × X)) [IsProbabilityMeasure ρ]
    (K : Kernel X Y) [IsMarkovKernel K] :
    (((Kernel.id : Kernel U U) ∥ₖ K) ∘ₘ ρ).fst = ρ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.fst_apply hs, ← Set.prod_univ, ← Set.prod_univ,
    Measure.bind_apply (hs.prod MeasurableSet.univ) (Kernel.aemeasurable _)]
  simp_rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, measure_univ, mul_one,
    Measure.dirac_apply' _ hs]
  change (∫⁻ a, (Prod.fst ⁻¹' s).indicator (fun _ => 1) a ∂ρ) = _
  rw [lintegral_indicator (measurable_fst hs)]
  simp [Set.prod_univ]

private theorem auxiliary_snd_apply {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (U × X)) [IsProbabilityMeasure ρ]
    (K : Kernel X Y) [IsMarkovKernel K] :
    (((Kernel.id : Kernel U U) ∥ₖ K) ∘ₘ ρ).snd = K ∘ₘ ρ.snd := by
  ext s hs
  rw [Measure.snd_apply hs, ← Set.univ_prod, Measure.bind_apply (MeasurableSet.univ.prod hs)
    (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, measure_univ, one_mul]
  unfold Measure.snd
  rw [lintegral_map (Kernel.measurable_coe K hs) measurable_snd]

/-- Data processing when only the receiver's component is garbled and the
auxiliary is carried through unchanged. -/
theorem jointInformation_parallelComp_le {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (U × X)) [IsProbabilityMeasure ρ]
    (K : Kernel X Y) [IsMarkovKernel K] :
    jointInformation (((Kernel.id : Kernel U U) ∥ₖ K) ∘ₘ ρ) ≤ jointInformation ρ := by
  unfold jointInformation
  rw [auxiliary_fst_apply, auxiliary_snd_apply, Measure.prod_comp_right]
  exact klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) ((Kernel.id : Kernel U U) ∥ₖ K)

/-- The mutual information between the auxiliary and the joint gain/output
observation for an arbitrary Borel law of the auxiliary and channel input. -/
noncomputable def fadingAuxiliaryInformation {U : Type*} [MeasurableSpace U]
    (μ : Measure ℂ) (ρ : Measure (U × ℂ)) : ℝ≥0∞ :=
  jointInformation (((Kernel.id : Kernel U U) ∥ₖ fadingReceiverKernel μ) ∘ₘ ρ)

/-- Theorem 1(a) → (b), and the power-constrained implication in (c).
The conclusion holds for all auxiliary/input joint laws, including every
finite-power input law in the paper. No fading moments are required. -/
theorem fading_lessNoisy_of_degraded (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hdegraded : ∃ K : Kernel CoherentOutput CoherentOutput, IsMarkovKernel K ∧
      ∀ x, K ∘ₘ fadingReceiverLaw μ₁ x = fadingReceiverLaw μ₂ x)
    {U : Type*} [MeasurableSpace U] (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ := by
  obtain ⟨K, hK, hrow⟩ := hdegraded
  let : IsMarkovKernel K := hK
  have hcomp : K ∘ₖ fadingReceiverKernel μ₁ = fadingReceiverKernel μ₂ := by
    ext x s hs
    have h := congrArg (fun M : Measure CoherentOutput => M s) (hrow x)
    rw [Kernel.comp_apply' _ _ _ hs, ← Measure.bind_apply hs (Kernel.aemeasurable _)]
    simpa only [fadingReceiverKernel_apply] using h
  unfold fadingAuxiliaryInformation
  have he : ((Kernel.id : Kernel U U) ∥ₖ fadingReceiverKernel μ₂) ∘ₘ ρ =
      ((Kernel.id : Kernel U U) ∥ₖ K) ∘ₘ
        (((Kernel.id : Kernel U U) ∥ₖ fadingReceiverKernel μ₁) ∘ₘ ρ) := by
    rw [Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, hcomp]
  rw [he]
  exact jointInformation_parallelComp_le _ K

/-- Stochastic dominance of the squared gains implies every auxiliary
information comparison in the less-noisy order. -/
theorem fading_lessNoisy_of_survival_order (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (horder : ∀ t ≥ 0, (μ₂.map (fun h => ‖h‖ ^ 2)) (Ioi t) ≤
      (μ₁.map (fun h => ‖h‖ ^ 2)) (Ioi t))
    {U : Type*} [MeasurableSpace U] (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ :=
  fading_lessNoisy_of_degraded μ₁ μ₂
    (fading_degraded_of_survival_order μ₁ μ₂ horder) ρ

end InfoTheory.PaperProofs.FadingBcStochasticOrders
