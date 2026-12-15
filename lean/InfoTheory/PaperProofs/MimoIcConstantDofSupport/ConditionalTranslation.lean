import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnSmoothedLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EntropyTranslation

/-! Conditional translations and Gaussian-reference conditional entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

def conditionalTranslate (P : Measure (Γ × (Fin n → ℝ))) (b : Γ → Fin n → ℝ) :
    Measure (Γ × (Fin n → ℝ)) := P.map (fun z => (z.1,z.2 + b z.1))

theorem conditionalTranslate_fst (P : Measure (Γ × (Fin n → ℝ)))
    (b : Γ → Fin n → ℝ) (hb : Measurable b) : (conditionalTranslate P b).fst = P.fst := by
  rw [conditionalTranslate, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  rfl

theorem conditionalTranslate_condKernel (P : Measure (Γ × (Fin n → ℝ)))
    [IsProbabilityMeasure P] (b : Γ → Fin n → ℝ) (hb : Measurable b)
    [IsProbabilityMeasure (conditionalTranslate P b)] :
    ∀ᵐ γ ∂P.fst, (conditionalTranslate P b).condKernel γ =
      (P.condKernel γ).map (fun x => x + b γ) := by
  let f : Γ × (Fin n → ℝ) → Fin n → ℝ := fun z => z.2 + b z.1
  have hf : Measurable f := by fun_prop
  let κ := (Kernel.id ×ₖ P.condKernel).map f
  letI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hf
  have hm : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,f z)) := by fun_prop
  have hdis : conditionalTranslate P b = (conditionalTranslate P b).fst ⊗ₘ κ := by
    rw [conditionalTranslate_fst P b hb]
    have hmap : conditionalTranslate P b = (P.fst ⊗ₘ P.condKernel).map (fun z => (z.1,f z)) := by
      rw [Measure.disintegrate]
      rfl
    rw [hmap]
    ext s hs
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
    congr 1 with γ
    rw [Kernel.map_apply' _ hf, Kernel.id_prod_apply' _ _ (hf (measurable_prodMk_left hs))]
    rfl
    exact measurable_prodMk_left hs
  have h := eq_condKernel_of_measure_eq_compProd κ hdis
  rw [conditionalTranslate_fst P b hb] at h
  filter_upwards [h] with γ hγ
  rw [← hγ, Kernel.map_apply _ hf]
  ext s hs
  rw [Measure.map_apply hf hs, Kernel.id_prod_apply' _ _ (hf hs),
    Measure.map_apply (by fun_prop) hs]
  rfl

/-- Conditional translation preserves Gaussian-reference entropy whenever
both reference costs and both conditional KL divergences are finite. -/
theorem conditionalTranslate_referenceEntropy (P : Measure (Γ × (Fin n → ℝ)))
    [IsProbabilityMeasure P] (b : Γ → Fin n → ℝ) (hb : Measurable b)
    (hP : ∀ i, Integrable (fun z => (z.2 i)^2) P)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate P b))
    (hKP : conditionalReferenceKL P (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate P b)
      (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤) :
    conditionalReferenceEntropy (conditionalTranslate P b) (vectorGaussian (0 : Fin n → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) =
    conditionalReferenceEntropy P (vectorGaussian (0 : Fin n → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) := by
  let T := conditionalTranslate P b
  have hmap : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  letI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  let Q := vectorGaussian (0 : Fin n → ℝ) 1
  let q := vectorGaussianPDF (0 : Fin n → ℝ) 1
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hq0 (x) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hci (S : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure S]
      (hs : ∀ i, Integrable (fun z => (z.2 i)^2) S) :
      Integrable (fun x => -Real.log (q x)) S.snd := by
    apply standard_vector_gaussian_cost_integrable
    intro i
    exact (integrable_map_measure
      (show AEStronglyMeasurable (fun x : Fin n → ℝ => (x i)^2) _ from
        (show Measurable (fun x : Fin n → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr (hs i)
  have hcp := hci P hP
  have hct := hci T hT
  have hp := conditionalReferenceEntropy_ae_ajn P Q q hq hq0 hQ hcp hKP
  have ht := conditionalReferenceEntropy_ae_ajn T Q q hq hq0 hQ hct hKT
  rw [show T.fst = P.fst from conditionalTranslate_fst P b hb] at ht
  have hk := conditionalTranslate_condKernel P b hb
  change conditionalReferenceEntropy T Q (fun x => -Real.log (q x)) =
    conditionalReferenceEntropy P Q (fun x => -Real.log (q x))
  have hc : Measurable (fun x => -Real.log (q x)) := hq.log.neg
  rw [conditionalReferenceEntropy_eq_kernel_integral T Q (fun x => -Real.log (q x)) hc hct hKT,
      conditionalReferenceEntropy_eq_kernel_integral P Q (fun x => -Real.log (q x)) hc hcp hKP,
      show T.fst = P.fst from conditionalTranslate_fst P b hb]
  apply integral_congr_ae
  filter_upwards [hp,ht,hk] with γ hpγ htγ hkγ
  change referenceMeasureEntropy (T.condKernel γ) Q _ = referenceMeasureEntropy (P.condKernel γ) Q _
  rw [htγ,hpγ,hkγ]
  unfold ajnDifferentialEntropy ajnDensity
  rw [translated_density_entropy]

open Lean in
run_cmd do
  for decl in #[``conditionalTranslate_fst, ``conditionalTranslate_condKernel, ``conditionalTranslate_referenceEntropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
