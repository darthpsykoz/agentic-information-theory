import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CanonicalPairEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalNoiseLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- In product coordinates, an independent translated complement contributes
at least its own entropy, even when the first coordinate reveals part of the
translation. -/
theorem canonical_independent_complement_lower {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    {d : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (f : Γ → X) (hf : Measurable f) (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (η : Measure X) [SigmaFinite η] (Q : Measure X) [IsProbabilityMeasure Q]
    (q : X → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (hν : ∀ i, Integrable (fun x => (x i)^2) ν)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod ν) b))
    (hKν : klDiv ν (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate (μ.prod ν) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hix : Integrable (fun z : X × (Fin d → ℝ) => -Real.log (q z.1))
      ((conditionalTranslate (μ.prod ν) b).map (Prod.map f id)))
    (hiy : Integrable (fun z : X × (Fin d → ℝ) => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 z.2))
      ((conditionalTranslate (μ.prod ν) b).map (Prod.map f id)))
    (hpair : klDiv ((conditionalTranslate (μ.prod ν) b).map (Prod.map f id))
      (Q.prod (vectorGaussian (0 : Fin d → ℝ) 1)) ≠ ⊤) :
    let P := (conditionalTranslate (μ.prod ν) b).map (Prod.map f id)
    canonicalDensityEntropy η P.fst + canonicalDensityEntropy volume ν ≤
      canonicalDensityEntropy (η.prod volume) P := by
  let T := conditionalTranslate (μ.prod ν) b
  let P := T.map (Prod.map f id)
  let G := vectorGaussian (0 : Fin d → ℝ) 1
  let g := vectorGaussianPDF (0 : Fin d → ℝ) 1
  have hmap : Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hf.prodMap measurable_id).aemeasurable).mpr inferInstance
  have hg : Measurable g := by unfold g vectorGaussianPDF; fun_prop
  have hg0 (x) : 0 < g x := by
    unfold g vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hG : G = volume.withDensity (fun x => ENNReal.ofReal (g x)) := vectorGaussian_eq_withDensity _ (by norm_num)
  have hc := canonical_pair_entropy_chain η volume Q G q g hq hg hq0 hg0 hQ hG P hix hiy hpair
  have hl := conditional_entropy_independent_noise_lower μ ν b hb f hf hν hT hKν hKT
  have hn := canonical_entropy_eq_gaussian_reference ν hν hKν
  change canonicalDensityEntropy η P.fst + canonicalDensityEntropy volume ν ≤ canonicalDensityEntropy (η.prod volume) P
  rw [hc,hn]
  linarith [hl]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``canonical_independent_complement_lower).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "canonical_independent_complement_lower depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
