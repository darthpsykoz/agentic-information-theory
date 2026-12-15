import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayeredEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerBox

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- The layered AJN inequality applied to independent uniformly sampled finite
codebooks, expressed in the same physical layer entropies as the direct bound. -/
theorem physical_code_layered_entropy {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth p q) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hAJN : Ajn2022FiniteRealLayer) :
    ∃ C : ℝ, ∀ (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (code : ConstantMimoCode K M N n),
      let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
      (∑ t : Fin L, ∑ i, Configuration.edgeSlope (p t.val) (q t.val) *
        physicalCodeLayerEntropy code Ψ v i t) ≤
      (n : ℝ) * C + ∑ j : Fin K, triangularOutputEntropy (fun a => flagOutputWidth p q a * 2)
        (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q) H Φ j (δ^2)
          (fun i => codeInputLaw code i (codeUniformMessageLaw code i))).snd := by
  obtain ⟨C,hC⟩ := layered_physical_entropy F hK Ψ Φ hΨ hspan hΦ hmΨ hmΦ hAJN
  refine ⟨C,?_⟩
  intro n δ hδ code
  let ν := fun i => codeInputLaw code i (codeUniformMessageLaw code i)
  haveI (i : Fin K) : IsProbabilityMeasure (ν i) := inferInstance
  have hm : ∀ i t b, Integrable (fun x => ‖x t b‖^2) (ν i) :=
    fun i t b => codeInputLaw_coordinate_integrable code i _ t b
  have he (i : Fin K) : layerPhysicalNoisyLaw i (Ψ i) (δ^2) (ν i) =
      smoothedLayerLaw (fun a => flagInputWidth p q a * 2)
        (physicalCleanLayerLaw (Ψ i) (ν i)) ⟨δ^2/2, by positivity⟩ :=
    layerPhysicalNoisyLaw_eq_smoothed i (Ψ i) (hΨ i) (δ^2) (sq_nonneg δ) (ν i)
  have h := hC n (δ^2) (by positivity) ν hm
  simp_rw [he] at h
  simpa only [physicalCodeLayerEntropy] using h

open Lean in
run_cmd do
  for decl in #[``physical_code_layered_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
