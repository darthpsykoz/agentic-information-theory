import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameReconstruction
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectSplitDPI

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Projecting the physical noisy input, while retaining the message, gives
independent Gaussian smoothing in the grouped layer coordinates. -/
theorem directSmoothedInputJoint_layer_coordinates {Γ : Type*} [MeasurableSpace Γ]
    {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (R : Measure (Γ × (Fin n → Fin M → ℂ))) [IsProbabilityMeasure R] :
    (directSmoothedInputJoint R j δ).map (Prod.map id (layerCleanCoordinates Φ)) =
      conditionalSmoothedLayerJoint (fun i => u i * 2)
        (R.map (Prod.map id (layerCleanCoordinates Φ))) ⟨δ^2/2, by positivity⟩ := by
  let C := layerCleanCoordinates (n := n) Φ
  let N : (Fin n → TinNoiseIndex K M → ℝ) → (∀ i : Fin L, Fin n → Fin (u i.val * 2) → ℝ) :=
    fun z i t a => layerNoiseExtraction j Φ (δ^2) (z t) i a
  have hC : Measurable C := by unfold C layerCleanCoordinates layerFrameCoordinate; fun_prop
  have hN : Measurable N := by unfold N layerNoiseExtraction layerFrameCoordinate; fun_prop
  have hprod := Measure.map_prod_map R (Measure.pi (fun _ : Fin n => tinNoiseLaw K M))
    (measurable_id.prodMap hC) hN
  rw [layerNoiseExtraction_block_law j Φ hΦ (δ^2) (sq_nonneg δ)] at hprod
  unfold directSmoothedInputJoint conditionalSmoothedLayerJoint
  rw [Measure.map_map (measurable_id.prodMap hC) (by fun_prop), hprod,
    Measure.map_map (by fun_prop) ((measurable_id.prodMap hC).prodMap hN)]
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · funext i t a
    change layerFrameCoordinate Φ (z.1.2 t + δ • (fun b => (z.2 t (j,b,false) : ℂ) + (z.2 t (j,b,true) : ℂ)*Complex.I)) i a =
      layerFrameCoordinate Φ (z.1.2 t) i a + layerNoiseExtraction j Φ (δ^2) (z.2 t) i a
    dsimp [layerNoiseExtraction,layerFrameCoordinate]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hδ, map_add, map_smul]
    rfl

open Lean in
run_cmd do
  for decl in #[``directSmoothedInputJoint_layer_coordinates] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
