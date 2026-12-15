import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectSplitDPI

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator
variable {J : Type*} [MeasurableSpace J] {K M m n : ℕ}

/-- Direct observation after an independent arbitrary interference block is
added to the physical output quadratures. -/
def directInterferedObservation (R : Measure (J × (Fin n → Fin M → ℂ)))
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (I : Measure (Fin n → Fin m → ℝ)) :
    Measure (J × (Fin n → Fin m → ℝ)) :=
  independentPostprocessJoint (directRealObservation R T) I (fun z y => y+z)

instance directRealObservation_probability (R : Measure (J × (Fin n → Fin M → ℂ)))
    [IsProbabilityMeasure R] (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsProbabilityMeasure (directRealObservation R T) := by
  unfold directRealObservation
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

/-- Independent interference can only reduce message information, and the
physical Gaussian split bounds the remaining direct information by that of the
smoothed complex input. -/
theorem directInterferedObservation_information_le
    (R : Measure (J × (Fin n → Fin M → ℂ))) [IsProbabilityMeasure R]
    (j : Fin K) (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ)
    (I : Measure (Fin n → Fin m → ℝ)) [IsProbabilityMeasure I] :
    jointMutualInformation (directInterferedObservation R T I) ≤
      jointMutualInformation (directSmoothedInputJoint R j δ) := by
  exact (independentPostprocessJoint_information_le (directRealObservation R T) I
      (fun z y => y+z) (by fun_prop)).trans (directRealObservation_information_le R j T δ hpsd)

open Lean in
run_cmd do
  for decl in #[``directRealObservation_probability, ``directInterferedObservation_information_le] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
