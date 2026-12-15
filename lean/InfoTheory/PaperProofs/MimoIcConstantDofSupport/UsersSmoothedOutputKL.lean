import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedOutputBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnSmoothedLayer

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal

/-- Independent finite-power inputs smoothed with positive Gaussian noise have
finite conditional output KL under every surjective linear output map. -/
theorem usersSmoothedOutput_conditionalKL_ne_top {k r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (hL : Function.Surjective L)
    (hR : ∀ i a, Integrable (fun p => (p.2 a)^2) (R i)) :
    let P := usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) L
    conditionalReferenceKL P (vectorGaussian (0 : Fin s → ℝ) 1) ≠ ⊤ := by
  let S : Fin k → Measure (Γ × (Fin r → ℝ)) := fun i => varianceSmoothedJoint (R i) v
  let P := usersOutputJoint S L
  have hLmeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure P := usersOutputJoint_probability S L hLmeas
  have hS (i : Fin k) (a : Fin r) : Integrable (fun p => (p.2 a)^2) (S i) :=
    varianceJoint_coordinate_sq_integrable (R i) v a (hR i a)
  have hmom (a : Fin s) : Integrable (fun p : (Fin k → Γ) × (Fin s → ℝ) => (p.2 a)^2) P := by
    apply (integrable_map_measure (g := fun x : Fin s → ℝ => (x a)^2)
      (show AEStronglyMeasurable (fun x : Fin s → ℝ => (x a)^2) _ from
        (show Measurable (fun x : Fin s → ℝ => (x a)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp
    exact usersOutputJoint_coordinate_sq S L hS a
  obtain ⟨B,hB,hbound⟩ := usersSmoothedOutput_joint_bound R v hv L hL
  exact conditionalReferenceKL_standard_ne_top_of_joint_bound P B hB hbound hmom

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``usersSmoothedOutput_conditionalKL_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "usersSmoothedOutput_conditionalKL_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
