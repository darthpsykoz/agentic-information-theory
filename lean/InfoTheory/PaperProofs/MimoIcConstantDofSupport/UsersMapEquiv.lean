import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalUsers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- Mapping each user's input commutes with applying an output function. -/
theorem usersOutputJoint_map_inputs {ι Γ X Y Z : Type*} [Fintype ι]
    [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    (R : ι → Measure (Γ × X)) [∀ i, IsProbabilityMeasure (R i)]
    (e : X → Y) (he : Measurable e) (f : (ι → Y) → Z) (hf : Measurable f) :
    usersOutputJoint (fun i => (R i).map (Prod.map id e)) f =
      usersOutputJoint R (fun x => f (fun i => e (x i))) := by
  let g : Γ × X → Γ × Y := Prod.map id e
  have hg : Measurable g := measurable_id.prodMap he
  have hp : Measure.pi (fun i => (R i).map g) =
      (Measure.pi R).map (fun z i => g (z i)) :=
    (Measure.pi_map_pi (f := fun _ => g) (fun _ => hg.aemeasurable)).symm
  unfold usersOutputJoint usersJoint
  rw [hp]
  have hpi : Measurable (fun z : ι → Γ × X => fun i => g (z i)) := by fun_prop
  rw [Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow Γ Y ι).measurable hpi,
    Measure.map_map (measurable_id.prodMap hf) (by fun_prop),
    Measure.map_map (measurable_id.prodMap (by fun_prop))
      (MeasurableEquiv.arrowProdEquivProdArrow Γ X ι).measurable]
  congr 1

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``usersOutputJoint_map_inputs).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "usersOutputJoint_map_inputs depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
