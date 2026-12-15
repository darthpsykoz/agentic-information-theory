import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- A finite Gaussian-reference KL identifies the reference expression with
canonical Lebesgue differential entropy. -/
theorem canonical_entropy_eq_gaussian_reference {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hm : ∀ i, Integrable (fun x => (x i)^2) μ)
    (hk : klDiv μ (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy volume μ =
      (∫ x, -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) ∂μ) -
        (klDiv μ (vectorGaussian (0 : Fin n → ℝ) 1)).toReal := by
  let q := vectorGaussianPDF (0 : Fin n → ℝ) 1
  let Q := vectorGaussian (0 : Fin n → ℝ) 1
  let g := fun x => (μ.rnDeriv volume x).toReal
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hq0 (x) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hQac : Q ≪ volume := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hac : μ ≪ volume := (klDiv_ne_top_iff.mp hk).1.trans hQac
  have hg : Measurable g := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hg0 (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have hμ := canonicalDensity_representation volume μ hac
  have hcost : Integrable (fun x => -Real.log (q x)) μ := standard_vector_gaussian_cost_integrable μ hm
  exact (reference_density_entropy volume g q hg hq hg0 hq0 μ Q hμ hQ hk hcost).2

/-- An independently shifted law has mutual information equal to the output
Lebesgue entropy minus the independent noise Lebesgue entropy. -/
theorem independent_shift_information_canonical {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (b : Γ → Fin n → ℝ) (hb : Measurable b)
    (hν : ∀ i, Integrable (fun x => (x i)^2) ν)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod ν) b))
    (hKν : klDiv ν (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate (μ.prod ν) b)
      (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤) :
    let T := conditionalTranslate (μ.prod ν) b
    (jointMutualInformation T).toReal = canonicalDensityEntropy volume T.snd - canonicalDensityEntropy volume ν := by
  let T := conditionalTranslate (μ.prod ν) b
  let Q := vectorGaussian (0 : Fin n → ℝ) 1
  have hmap : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hs (i : Fin n) : Integrable (fun x => (x i)^2) T.snd := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin n → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr
    exact hT i
  have hchain := jointMutualInformation_add_klDiv_output T Q
  change jointMutualInformation T + klDiv T.snd Q = conditionalReferenceKL T Q at hchain
  have hsK : klDiv T.snd Q ≠ ⊤ := by
    intro he
    rw [show klDiv T.snd Q = ⊤ from he, add_top] at hchain
    exact hKT hchain.symm
  have hh := independent_shift_information_entropy μ ν b hb hν hT hKν hKT
  change (jointMutualInformation T).toReal = canonicalDensityEntropy volume T.snd - canonicalDensityEntropy volume ν
  rw [canonical_entropy_eq_gaussian_reference T.snd hs hsK,
      canonical_entropy_eq_gaussian_reference ν hν hKν]
  exact hh

open Lean in
run_cmd do
  for decl in #[``canonical_entropy_eq_gaussian_reference, ``independent_shift_information_canonical] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
