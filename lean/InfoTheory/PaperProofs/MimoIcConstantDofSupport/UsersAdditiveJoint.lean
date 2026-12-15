import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalUsers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalAdditiveDomination

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {k r s : ℕ}

/-- Independent userwise additive noises can be collected into one independent
noise tuple before the linear output map. -/
theorem usersOutputJoint_additive (R : Fin k → Measure (Γ × (Fin r → ℝ)))
    [∀ i, IsProbabilityMeasure (R i)] (N : Measure (Fin r → ℝ)) [IsProbabilityMeasure N]
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    usersOutputJoint (fun i => additiveJoint (R i) N) L =
      additiveJoint (usersOutputJoint R L) ((Measure.pi fun _ : Fin k => N).map L) := by
  let f : ((Γ × (Fin r → ℝ)) × (Fin r → ℝ)) → Γ × (Fin r → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  let E := MeasurableEquiv.arrowProdEquivProdArrow (Γ × (Fin r → ℝ)) (Fin r → ℝ) (Fin k)
  let U : (Fin k → Γ × (Fin r → ℝ)) → (Fin k → Γ) × (Fin s → ℝ) :=
    fun z => (fun i => (z i).1, L (fun i => (z i).2))
  have hf : Measurable f := by unfold f; fun_prop
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hU : Measurable U := by unfold U; fun_prop
  have hpi : (Measure.pi (fun i => (R i).prod N)).map E =
      (Measure.pi R).prod (Measure.pi fun _ : Fin k => N) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ R (fun _ => N)).map_eq
  unfold usersOutputJoint usersJoint additiveJoint
  have hpi' : Measure.pi (fun i => ((R i).prod N).map f) =
      (Measure.pi fun i => (R i).prod N).map (fun z i => f (z i)) :=
    (Measure.pi_map_pi (f := fun _ => f) (fun _ => hf.aemeasurable)).symm
  rw [hpi']
  have hUmap : ((Measure.pi R).map (MeasurableEquiv.arrowProdEquivProdArrow Γ (Fin r → ℝ) (Fin k))).map (Prod.map id L) =
      (Measure.pi R).map U := by
    rw [Measure.map_map (measurable_id.prodMap hL)
      (MeasurableEquiv.arrowProdEquivProdArrow Γ (Fin r → ℝ) (Fin k)).measurable]
    rfl
  rw [hUmap, Measure.map_prod_map (Measure.pi R) (Measure.pi fun _ : Fin k => N) hU hL, ← hpi]
  conv_lhs => rw [Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow Γ (Fin r → ℝ) (Fin k)).measurable
    (by fun_prop : Measurable (fun z : Fin k → ((Γ × (Fin r → ℝ)) × (Fin r → ℝ)) => fun i => f (z i))),
    Measure.map_map (measurable_id.prodMap hL) (by fun_prop)]
  conv_rhs => rw [Measure.map_map (hU.prodMap hL) E.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  ext
  · rfl
  · change L ((fun i => (z i).1.2) + (fun i => (z i).2)) _ = _
    rw [map_add]
    rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``usersOutputJoint_additive).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "usersOutputJoint_additive depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
