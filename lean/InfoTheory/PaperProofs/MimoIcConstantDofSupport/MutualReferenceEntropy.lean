import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Mutual information is the difference between the output reference
entropy and the conditional reference entropy, whenever the joint reference
cost is finite. The same cost function appears in both entropies. -/
theorem mutualInformation_eq_reference_entropy_difference {Γ X : Type*}
    [MeasurableSpace Γ] [StandardBorelSpace Γ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (c : X → ℝ)
    (hfin : conditionalReferenceKL P Q ≠ ⊤) :
    (jointMutualInformation P).toReal =
      ((∫ x, c x ∂P.snd) - (klDiv P.snd Q).toReal) -
        conditionalReferenceEntropy P Q c := by
  have h := jointMutualInformation_add_klDiv_output P Q
  have h' : jointMutualInformation P + klDiv P.snd Q = conditionalReferenceKL P Q := h
  have ha : jointMutualInformation P ≠ ⊤ := by
    intro he
    rw [he, top_add] at h'
    exact hfin h'.symm
  have hb : klDiv P.snd Q ≠ ⊤ := by
    intro he
    rw [he, add_top] at h'
    exact hfin h'.symm
  have hr := congrArg ENNReal.toReal h'
  rw [ENNReal.toReal_add ha hb] at hr
  unfold conditionalReferenceEntropy
  linarith

open Lean in
run_cmd do
  for decl in #[``mutualInformation_eq_reference_entropy_difference] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
