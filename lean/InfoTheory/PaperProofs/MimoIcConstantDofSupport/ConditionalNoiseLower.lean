import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UnconditionalPairEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- A translated independent noise retains its entropy under fine
conditioning; coarsening that conditioning can only increase it. -/
theorem conditional_entropy_independent_noise_lower {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ] {n : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (b : Γ → Fin n → ℝ) (hb : Measurable b) (f : Γ → Δ) (hf : Measurable f)
    (hν : ∀ i, Integrable (fun x => (x i)^2) ν)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod ν) b))
    (hKν : klDiv ν (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate (μ.prod ν) b)
      (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤) :
    ((∫ x, -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) ∂ν) -
      (klDiv ν (vectorGaussian (0 : Fin n → ℝ) 1)).toReal) ≤
    conditionalReferenceEntropy ((conditionalTranslate (μ.prod ν) b).map (Prod.map f id))
      (vectorGaussian (0 : Fin n → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) := by
  let Q := vectorGaussian (0 : Fin n → ℝ) 1
  let c := fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)
  let T := conditionalTranslate (μ.prod ν) b
  have hmap : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hm (i : Fin n) : Integrable (fun z : Γ × (Fin n → ℝ) => (z.2 i)^2) (μ.prod ν) := by
    have he : (μ.prod ν).snd = ν := Measure.snd_prod
    have hi := hν i
    rw [← he] at hi
    exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin n → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp hi
  have hk : conditionalReferenceKL (μ.prod ν) Q = klDiv ν Q := by
    unfold conditionalReferenceKL
    rw [Measure.fst_prod, klDiv_prod_common_left]
  have hs : conditionalReferenceEntropy (μ.prod ν) Q c =
      (∫ x, c x ∂ν) - (klDiv ν Q).toReal := by
    unfold conditionalReferenceEntropy
    rw [Measure.snd_prod, hk]
  have ht := conditionalTranslate_referenceEntropy (μ.prod ν) b hb hm hT (by rw [hk]; exact hKν) hKT
  have hc := conditionalReferenceEntropy_coarsen T Q c f hf hKT
  rw [ht, hs] at hc
  exact hc

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditional_entropy_independent_noise_lower).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditional_entropy_independent_noise_lower depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
