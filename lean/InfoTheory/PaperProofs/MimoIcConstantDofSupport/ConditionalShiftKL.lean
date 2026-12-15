import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ShiftedAjnLayer

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal

/-- A finite-energy conditioning-dependent shift followed by measurable
coarsening preserves finiteness of Gaussian-reference conditional KL under a
uniform conditional density bound. -/
theorem conditionalTranslate_coarsen_kl_ne_top {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ] {n : ℕ}
    (P : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure P]
    (b : Γ → Fin n → ℝ) (hb : Measurable b) (f : Γ → Δ) (hf : Measurable f)
    (B : ℝ) (hB : 0 < B)
    (hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B))
    (hP : ∀ i, Integrable (fun z => (z.2 i)^2) P)
    (hb2 : ∀ i, Integrable (fun γ => (b γ i)^2) P.fst) :
    conditionalReferenceKL ((conditionalTranslate P b).map (Prod.map f id))
      (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤ := by
  let T := conditionalTranslate P b
  have hTmeas : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).mpr inferInstance
  have hT := conditionalReferenceKL_standard_ne_top_of_joint_bound T B hB
    (conditionalTranslate_joint_bound P b hb B hdom)
    (conditionalTranslate_coordinate_sq P b hb hP hb2)
  exact ne_top_of_le_ne_top hT (conditionalReferenceKL_coarsen T _ f hf)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_coarsen_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_coarsen_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
