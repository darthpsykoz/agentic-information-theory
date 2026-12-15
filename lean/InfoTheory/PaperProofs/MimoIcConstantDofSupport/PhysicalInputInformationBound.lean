import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalInputInformation

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Mutual information in the physical smoothed input is controlled by its
actual conditional layer entropies and a code-independent noise constant. -/
theorem physical_smoothed_input_information_le {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (horth : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (hspan : Submodule.span ℂ (Set.range Φ) = ⊤)
    (δ : ℝ) (hδ : 0 < δ) (R : Measure (Γ × (Fin n → Fin M → ℂ))) [IsProbabilityMeasure R]
    (hR : ∀ t b, Integrable (fun z => ‖z.2 t b‖^2) R) :
    let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
    let P := directSmoothedInputJoint R j δ
    jointMutualInformation P ≠ ⊤ ∧
    (jointMutualInformation P).toReal ≤
      (∑ t : Fin L, triangularInputLayerEntropy (fun i => u i * 2)
        (smoothedLayerLaw (fun i => u i * 2) (R.snd.map (layerCleanCoordinates Φ)) v) t) +
        (n : ℝ)*(∑ t : Fin L, layerEntropyLowerConstant (u t.val * 2) v) := by
  let C := layerCleanCoordinates (n := n) Φ
  let S := R.map (Prod.map id C)
  let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    change δ^2/2 = 0 at hh
    have hp : 0 < δ^2/2 := by positivity
    linarith
  have hC : Measurable C := by unfold C layerCleanCoordinates layerFrameCoordinate; fun_prop
  haveI : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hC).aemeasurable).mpr inferInstance
  have hmom (t : Fin n) (b : Fin M) : Integrable (fun x : Fin n → Fin M → ℂ => ‖x t b‖^2) R.snd := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → Fin M → ℂ => ‖x t b‖^2) R.snd from (by fun_prop : Measurable (fun x : Fin n → Fin M → ℂ => ‖x t b‖^2)).aestronglyMeasurable) measurable_snd.aemeasurable).mpr
    exact hR t b
  have hS (t : Fin L) (i : Fin n) (a : Fin (u t.val * 2)) :
      Integrable (fun z => (z.2 t i a)^2) S := by
    apply (integrable_map_measure (by fun_prop) (measurable_id.prodMap hC).aemeasurable).mpr
    have h := layerCleanCoordinates_sq_integrable Φ R.snd hmom t i a
    exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → Fin M → ℂ => (C x t i a)^2) R.snd from ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp ((measurable_pi_apply t).comp hC))).pow_const 2 |>.aestronglyMeasurable) measurable_snd.aemeasurable).mp h
  have hsnd : S.snd = R.snd.map C := by
    unfold S Measure.snd
    rw [Measure.map_map measurable_snd (measurable_id.prodMap hC),
      Measure.map_map hC measurable_snd]
    rfl
  have hi := conditionalSmoothedLayer_information_le (fun i => u i * 2) S v hv hS
  have heq := layer_coordinates_information_eq Φ horth hspan (directSmoothedInputJoint R j δ)
  rw [directSmoothedInputJoint_layer_coordinates j Φ horth δ (le_of_lt hδ) R] at heq
  change jointMutualInformation (conditionalSmoothedLayerJoint (fun i => u i * 2) S v) = _ at heq
  dsimp only
  rw [← heq]
  simpa only [hsnd] using hi

open Lean in
run_cmd do
  for decl in #[``physical_smoothed_input_information_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
