import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftBlock

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Adding an independent random block cannot decrease canonical differential
entropy when the relevant Gaussian reference costs and moments are finite. -/
theorem blockIndependentShift_entropy_ge {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n r : ℕ} (μ : Measure Γ) (ν : Measure (Fin n → Fin r → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Γ → Fin n → Fin r → ℝ) (hb : Measurable b)
    (hν : ∀ i, Integrable (fun x => (x i)^2) (ν.map (blockUnflatten n r).symm))
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      ((blockIndependentShift μ ν b).map (Prod.map id (blockUnflatten n r).symm)))
    (hKν : klDiv (ν.map (blockUnflatten n r).symm) (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL
      ((blockIndependentShift μ ν b).map (Prod.map id (blockUnflatten n r).symm))
      (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) ν ≤
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ))))
        (blockIndependentShift μ ν b).snd := by
  have hh := blockIndependentShift_information_entropy μ ν b hb hν hT hKν hKT
  have hn : 0 ≤ (jointMutualInformation (blockIndependentShift μ ν b)).toReal := ENNReal.toReal_nonneg
  linarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``blockIndependentShift_entropy_ge).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "blockIndependentShift_entropy_ge depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
