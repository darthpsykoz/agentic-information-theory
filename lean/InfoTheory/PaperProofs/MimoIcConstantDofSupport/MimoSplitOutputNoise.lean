import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossProjection

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

/-- The two explicitly reserved standard-Gaussian coordinate blocks are independent. -/
theorem mimoOutputNoise_sum_split {n r : ℕ} :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1))).map
      (fun z => (fun t i => z t (.inl i), fun t i => z t (.inr i))) =
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => gaussianReal 0 1))).prod
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => gaussianReal 0 1))) := by
  let G := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)
  have he : Measurable E := E.measurable
  haveI : IsProbabilityMeasure ((Measure.pi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1)).map E) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1))
    (f := fun _ => E) (fun _ => he.aemeasurable)
  have hs : (Measure.pi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1)).map E = G.prod G :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1)).map_eq
  rw [hs] at h
  have hp := (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin n => G) (fun _ : Fin n => G)).map_eq
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)] at hp
  exact hp

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoOutputNoise_sum_split).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoOutputNoise_sum_split depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
