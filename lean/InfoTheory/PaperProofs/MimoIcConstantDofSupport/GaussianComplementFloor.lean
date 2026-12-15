import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CanonicalComplement
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianReferenceBounds

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- A conditionally translated independent Gaussian complement supplies a
fixed entropy contribution per channel use. -/
theorem canonical_gaussian_complement_floor {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    {n r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (f : Γ → X) (hf : Measurable f) (b : Γ → Fin (n*r) → ℝ) (hb : Measurable b)
    (η : Measure X) [SigmaFinite η] (Q : Measure X) [IsProbabilityMeasure Q]
    (q : X → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (v : ℝ≥0) (hv : v ≠ 0)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b))
    (hKT : conditionalReferenceKL
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b)
      (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤)
    (hix : Integrable (fun z : X × (Fin (n*r) → ℝ) => -Real.log (q z.1))
      ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)))
    (hiy : Integrable (fun z : X × (Fin (n*r) → ℝ) => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 z.2))
      ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)))
    (hpair : klDiv ((conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id))
      (Q.prod (vectorGaussian (0 : Fin (n*r) → ℝ) 1)) ≠ ⊤) :
    let P := (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) b).map (Prod.map f id)
    canonicalDensityEntropy η P.fst +
      (n : ℝ) * ((r : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) ≤
      canonicalDensityEntropy (η.prod volume) P := by
  have h := canonical_independent_complement_lower μ (vectorGaussian (0 : Fin (n*r) → ℝ) v)
    f hf b hb η Q q hq hq0 hQ (varianceGaussian_coordinate_sq_integrable v) hT
    (vectorGaussian_standard_kl_ne_top v hv) hKT hix hiy hpair
  have hg := vectorGaussian_entropy_floor (d := n*r) v hv
  have hflo : (n : ℝ) * ((r : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) ≤
      canonicalDensityEntropy volume (vectorGaussian (0 : Fin (n*r) → ℝ) v) := by
    convert hg using 1 <;> push_cast <;> ring
  linarith [h, hflo]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``canonical_gaussian_complement_floor).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "canonical_gaussian_complement_floor depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
