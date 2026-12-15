import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossPhysical

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

/-- The product of independently smoothed user-input laws can be generated
by drawing the clean user blocks and the user-noise blocks independently. -/
theorem physicalNoisyInputLaw_pi {K M n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.pi (fun i => physicalNoisyInputLaw i (δ^2) (ν i)) =
      ((Measure.pi ν).prod (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin n => tinNoiseLaw K M)).map
        (fun z i t => z.1 i t + δ • (fun b => (z.2 i t (i,b,false) : ℂ) +
          (z.2 i t (i,b,true) : ℂ)*Complex.I)) := by
  have hsqrt : Real.sqrt (δ^2) = δ := Real.sqrt_sq hδ
  let U := Measure.pi (fun i : Fin K => (ν i).prod (Measure.pi fun _ : Fin n => tinNoiseLaw K M))
  let f : (∀ i : Fin K, (Fin n → Fin M → ℂ) × (Fin n → TinNoiseIndex K M → ℝ)) →
      (∀ i : Fin K, Fin n → Fin M → ℂ) × (∀ i : Fin K, Fin n → TinNoiseIndex K M → ℝ) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have hf : Measurable f := by unfold f; fun_prop
  have hp : U.map f = (Measure.pi ν).prod (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin n => tinNoiseLaw K M) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ ν (fun _ => Measure.pi fun _ : Fin n => tinNoiseLaw K M)).map_eq
  have hg : Measurable (fun z : (∀ i : Fin K, Fin n → Fin M → ℂ) ×
      (∀ i : Fin K, Fin n → TinNoiseIndex K M → ℝ) =>
      fun i t => z.1 i t + δ • (fun b => (z.2 i t (i,b,false) : ℂ) +
        (z.2 i t (i,b,true) : ℂ)*Complex.I)) := by fun_prop
  rw [← hp, Measure.map_map hg hf]
  unfold physicalNoisyInputLaw
  rw [← Measure.pi_map_pi (fun i => (show Measurable (fun z : (Fin n → Fin M → ℂ) ×
    (Fin n → TinNoiseIndex K M → ℝ) => fun t => z.1 t + Real.sqrt (δ^2) •
      (fun b => (z.2 t (i,b,false) : ℂ) + (z.2 t (i,b,true) : ℂ)*Complex.I)) by fun_prop).aemeasurable)]
  simp only [hsqrt]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``physicalNoisyInputLaw_pi).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "physicalNoisyInputLaw_pi depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
