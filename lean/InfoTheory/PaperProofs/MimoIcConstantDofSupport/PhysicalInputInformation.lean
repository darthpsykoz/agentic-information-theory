import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalConditionalSmoothing

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- A complete orthonormal frame preserves the mutual information between an
arbitrary conditioning variable and a physical vector block. -/
theorem layer_coordinates_information_eq {Γ : Type*} [MeasurableSpace Γ]
    {u : ℕ → ℕ} {L M n : ℕ} (Φ : layerFrameIndex u L → Fin M → ℂ)
    (horth : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (hspan : Submodule.span ℂ (Set.range Φ) = ⊤)
    (R : Measure (Γ × (Fin n → Fin M → ℂ))) [IsProbabilityMeasure R] :
    jointMutualInformation (R.map (Prod.map id (layerCleanCoordinates Φ))) = jointMutualInformation R := by
  let C := layerCleanCoordinates (n := n) Φ
  let D : (∀ i : Fin L, Fin n → Fin (u i.val * 2) → ℝ) → (Fin n → Fin M → ℂ) :=
    fun x t => ∑ i : Fin L, synthesize (fun a => Φ ⟨i,a⟩) (x i t)
  have hC : Measurable C := by unfold C layerCleanCoordinates layerFrameCoordinate; fun_prop
  have hD : Measurable D := by
    unfold D
    apply measurable_pi_lambda
    intro t
    apply Finset.measurable_sum
    intro i hi
    exact (continuous_synthesize (fun a => Φ ⟨i,a⟩)).measurable.comp
      ((measurable_pi_apply t).comp (measurable_pi_apply i))
  have hDC : D ∘ C = id := by
    funext x t
    exact layerFrame_reconstruct Φ horth hspan (x t)
  have hmap : (R.map (Prod.map id C)).map (Prod.map id D) = R := by
    rw [Measure.map_map (measurable_id.prodMap hD) (measurable_id.prodMap hC)]
    have heq : (Prod.map (id : Γ → Γ) D ∘ Prod.map id C) = id := by
      funext x
      change (x.1, D (C x.2)) = x
      have hh := congrFun hDC x.2
      exact Prod.ext rfl hh
    rw [heq, Measure.map_id]
  apply le_antisymm (jointMutualInformation_map_le R measurable_id hC)
  have hle := jointMutualInformation_map_le (R.map (Prod.map id C)) measurable_id hD
  rw [hmap] at hle
  exact hle

open Lean in
run_cmd do
  for decl in #[``layer_coordinates_information_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
