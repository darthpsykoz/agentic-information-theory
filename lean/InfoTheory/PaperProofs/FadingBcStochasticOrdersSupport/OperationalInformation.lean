import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MoreCapable
import Mathlib.Probability.Kernel.Posterior

/-! The actual conditioned input information and the channel chain rule
used by the more-capable fading broadcast capacity formula. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The point-to-point coherent mutual information is the information of the
input law followed by the actual fading channel kernel. -/
theorem fadingInputInformation_eq_joint (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fadingAuxiliaryInformation μ (ν.map (fun x => (x, x))) =
      jointInformation (ν ⊗ₘ fadingReceiverKernel μ) := by
  change fadingAuxiliaryInformation μ (ν.map Function.diag) = _
  rw [← Measure.compProd_id]
  unfold fadingAuxiliaryInformation
  rw [Measure.parallelComp_comp_compProd, Kernel.comp_id]

/-- Conditional mutual information for an auxiliary law and the conditional
input kernel it induces, defined by averaging point-to-point information. -/
noncomputable def fadingConditionalInformation {U : Type*} [MeasurableSpace U]
    (μ : Measure ℂ) (ν : Measure U) (κ : Kernel U ℂ) : ℝ≥0∞ :=
  ∫⁻ u, fadingAuxiliaryInformation μ ((κ u).map (fun x => (x, x))) ∂ν

/-- Conditional relative entropy is measurable for two coherent-output kernels. -/
theorem measurable_coherentKernelKL {A : Type*} [MeasurableSpace A]
    (W Q : Kernel A CoherentOutput) [IsMarkovKernel W] [IsMarkovKernel Q] :
    Measurable (fun x => klDiv (W x) (Q x)) := by
  classical
  let f (z : A × CoherentOutput) := ENNReal.ofReal (klFun ((W.rnDeriv Q z.1 z.2).toReal))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp
      (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv W Q)))
  have h (x : A) : klDiv (W x) (Q x) =
      if W x ≪ Q x then ∫⁻ y, f (x, y) ∂Q x else ⊤ := by
    rw [klDiv_eq_lintegral_klFun]
    split_ifs with ha
    · apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := W) (η := Q) (a := x)] with y hy
      simp only [f, hy]
    · rfl
  simp_rw [h]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous W Q)
    (hf.lintegral_kernel_prod_right' (κ := Q)) measurable_const

/-- A coherent receiver's conditional relative entropy to a reference output
decomposes into the marginal relative entropy and mutual information. -/
theorem fading_relativeInformation_chain (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M : Measure CoherentOutput) [IsProbabilityMeasure M] :
    (∫⁻ x, klDiv (fadingReceiverKernel μ x) M ∂ν) =
      klDiv (fadingReceiverKernel μ ∘ₘ ν) M +
        fadingAuxiliaryInformation μ (ν.map (fun x => (x, x))) := by
  let W := fadingReceiverKernel μ
  let J := ν ⊗ₘ W
  let R := W ∘ₘ ν
  let η := W†ν
  have hs (N : Measure CoherentOutput) [IsProbabilityMeasure N] :
      klDiv (J.map Prod.swap) (N.prod ν) = klDiv J (ν.prod N) := by
    rw [← Measure.prod_swap]
    exact flash_klDiv_map_equiv _ _ (MeasurableEquiv.prodComm : ℂ × CoherentOutput ≃ᵐ CoherentOutput × ℂ)
  have h := klDiv_compProd_eq_add R M η (Kernel.const CoherentOutput ν)
  rw [show R ⊗ₘ η = J.map Prod.swap from compProd_posterior_eq_map_swap,
    Measure.compProd_const, Measure.compProd_const, hs M, hs R] at h
  have hJ : jointInformation J = klDiv J (ν.prod R) := by
    unfold jointInformation
    rw [show J = ν ⊗ₘ W from rfl, Measure.fst_compProd, Measure.snd_compProd]
  change (∫⁻ x, klDiv (W x) M ∂ν) = klDiv R M + _
  rw [fadingInputInformation_eq_joint μ ν, show ν ⊗ₘ W = J from rfl, hJ, ← h,
    ← Measure.compProd_const, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  rfl

/-- The single-letter Markov-chain identity for the actual coherent channel
and arbitrary auxiliary kernels, in extended nonnegative information units. -/
theorem fading_information_chain {U : Type*} [MeasurableSpace U] (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ] :
    fadingAuxiliaryInformation μ ((κ ∘ₘ ν).map (fun x => (x, x))) =
      fadingAuxiliaryInformation μ (ν ⊗ₘ κ) + fadingConditionalInformation μ ν κ := by
  let W := fadingReceiverKernel μ
  let M := W ∘ₘ κ ∘ₘ ν
  have h0 : fadingAuxiliaryInformation μ ((κ ∘ₘ ν).map (fun x => (x, x))) =
      ∫⁻ x, klDiv (W x) M ∂(κ ∘ₘ ν) := by
    have hh := fading_relativeInformation_chain μ (κ ∘ₘ ν) M
    rw [show W ∘ₘ (κ ∘ₘ ν) = M from rfl, klDiv_self, zero_add] at hh
    exact hh.symm
  have hU : fadingAuxiliaryInformation μ (ν ⊗ₘ κ) =
      ∫⁻ u, klDiv ((W ∘ₖ κ) u) M ∂ν := by
    unfold fadingAuxiliaryInformation jointInformation
    rw [Measure.parallelComp_comp_compProd, Measure.fst_compProd, Measure.snd_compProd,
      ← Measure.comp_assoc, ← Measure.compProd_const, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
    rfl
  rw [h0, hU, fadingConditionalInformation]
  change (∫⁻ x, klDiv (W x) M ∂ν.bind κ) = _
  have hmW : Measurable (fun x => klDiv (W x) M) :=
    measurable_coherentKernelKL W (Kernel.const ℂ M)
  rw [Measure.lintegral_bind (Kernel.aemeasurable κ) hmW.aemeasurable]
  calc
    _ = ∫⁻ u, klDiv ((W ∘ₖ κ) u) M +
        fadingAuxiliaryInformation μ ((κ u).map (fun x => (x,x))) ∂ν := by
      apply lintegral_congr
      intro u
      rw [Kernel.comp_apply]
      exact fading_relativeInformation_chain μ (κ u) M
    _ = _ := lintegral_add_left (measurable_coherentKernelKL (W ∘ₖ κ) (Kernel.const U M)) _

/-- More-capable order can be applied inside the conditional input
experiment with only finite total input power, as in the converse. -/
theorem fading_conditionalInformation_le {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hpow : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν)) :
    fadingConditionalInformation μ₂ ν κ ≤ fadingConditionalInformation μ₁ ν κ := by
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_integrable_of_integrable_comp hpow] with u hu
  exact fading_moreCapable_of_truncation_order hImmse μ₁ μ₂ hμ₁ hμ₂ horder (κ u) hu

open Lean in
run_cmd do
  for result in #[``fadingInputInformation_eq_joint, ``measurable_coherentKernelKL, ``fading_relativeInformation_chain,
      ``fading_information_chain, ``fading_conditionalInformation_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
