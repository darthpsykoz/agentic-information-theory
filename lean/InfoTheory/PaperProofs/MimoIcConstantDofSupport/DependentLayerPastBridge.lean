import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChainSteps
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast

/-! Identifying the unconditioned layer-past convention. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

theorem dependentLayerPastJoint_unit_eq {L n : ℕ} (r : ℕ → ℕ)
    (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i)) [IsProbabilityMeasure μ] (t : Fin L) :
    dependentLayerPastJoint (E := fun a => Fin n → Fin (r a) → ℝ) (unitReferenceJoint μ) t =
      (layerPastJoint r μ t).map (Prod.map (fun x => ((),x)) id) := by
  unfold dependentLayerPastJoint unitReferenceJoint layerPastJoint
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``dependentLayerPastJoint_unit_eq).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "dependentLayerPastJoint_unit_eq depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
