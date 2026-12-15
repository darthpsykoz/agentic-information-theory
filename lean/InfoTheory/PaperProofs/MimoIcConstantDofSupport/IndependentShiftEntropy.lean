import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MutualReferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalTranslation

/-! Mutual information of an independently shifted observation. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Adding a common independent coordinate does not change KL divergence. -/
theorem klDiv_prod_common_left {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (μ : Measure Γ) (ν Q : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] : klDiv (μ.prod ν) (μ.prod Q) = klDiv ν Q := by
  have h1 := klDiv_map_le (μ.prod ν) (μ.prod Q) measurable_swap
  have h2 := klDiv_map_le (ν.prod μ) (Q.prod μ) measurable_swap
  rw [Measure.prod_swap, Measure.prod_swap] at h1 h2
  have hkl : klDiv (ν.prod μ) (Q.prod μ) = klDiv ν Q := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  exact le_antisymm (h2.trans_eq hkl) (hkl.symm ▸ h1)

/-- An independent translation changes only output entropy: the conditional
entropy remains the entropy of the independent noise law. -/
theorem independent_shift_information_entropy {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (b : Γ → Fin n → ℝ) (hb : Measurable b)
    (hν : ∀ i, Integrable (fun x => (x i)^2) ν)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod ν) b))
    (hKν : klDiv ν (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate (μ.prod ν) b)
      (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤) :
    let T := conditionalTranslate (μ.prod ν) b
    (jointMutualInformation T).toReal =
      ((∫ x, -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) ∂T.snd) -
        (klDiv T.snd (vectorGaussian (0 : Fin n → ℝ) 1)).toReal) -
      ((∫ x, -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) ∂ν) -
        (klDiv ν (vectorGaussian (0 : Fin n → ℝ) 1)).toReal) := by
  let Q := vectorGaussian (0 : Fin n → ℝ) 1
  let c := fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)
  let T := conditionalTranslate (μ.prod ν) b
  have hmap : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hm (i : Fin n) : Integrable (fun z : Γ × (Fin n → ℝ) => (z.2 i)^2) (μ.prod ν) := by
    have he : (μ.prod ν).snd = ν := Measure.snd_prod
    rw [← he] at hν
    exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin n → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp (hν i)
  have hk : conditionalReferenceKL (μ.prod ν) Q = klDiv ν Q := by
    unfold conditionalReferenceKL
    rw [Measure.fst_prod, klDiv_prod_common_left]
  have hs : conditionalReferenceEntropy (μ.prod ν) Q c =
      (∫ x, c x ∂ν) - (klDiv ν Q).toReal := by
    unfold conditionalReferenceEntropy
    rw [Measure.snd_prod, hk]
  have ht := conditionalTranslate_referenceEntropy (μ.prod ν) b hb hm hT (by rw [hk]; exact hKν) hKT
  have hi := mutualInformation_eq_reference_entropy_difference T Q c hKT
  rw [ht,hs] at hi
  exact hi

open Lean in
run_cmd do
  for decl in #[``klDiv_prod_common_left, ``independent_shift_information_entropy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
