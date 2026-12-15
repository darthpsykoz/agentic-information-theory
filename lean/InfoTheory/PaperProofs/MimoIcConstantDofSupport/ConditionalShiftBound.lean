import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalTranslation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalDominatedKL

/-! Bounded conditional densities under shifts and conditioning coarsening. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

variable {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ] {n : ℕ}

/-- A measurable shift in the second coordinate preserves the product of any
finite first-coordinate measure with Lebesgue measure. -/
theorem map_conditional_shift_prod (μ : Measure Γ) [IsFiniteMeasure μ]
    (b : Γ → Fin n → ℝ) (hb : Measurable b) :
    (μ.prod (volume : Measure (Fin n → ℝ))).map (fun z => (z.1,z.2+b z.1)) =
      μ.prod volume := by
  have hf : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.prod_apply hs]
  congr 1 with γ
  have ht := congrArg (fun m : Measure (Fin n → ℝ) => m (Prod.mk γ ⁻¹' s))
    (map_add_right_eq_self (volume : Measure (Fin n → ℝ)) (b γ))
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)] at ht
  exact ht

/-- A uniform joint density bound survives a conditioning-dependent shift. -/
theorem conditionalTranslate_joint_bound (P : Measure (Γ × (Fin n → ℝ)))
    [IsProbabilityMeasure P] (b : Γ → Fin n → ℝ) (hb : Measurable b) (B : ℝ)
    (hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B)) :
    conditionalTranslate P b ≤ ((conditionalTranslate P b).fst.prod volume).withDensity
      (fun _ => ENNReal.ofReal B) := by
  have hf : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  have hm := Measure.map_mono hdom hf
  rw [withDensity_const, Measure.map_smul _ hf.aemeasurable,
    map_conditional_shift_prod P.fst b hb] at hm
  rw [conditionalTranslate_fst P b hb, withDensity_const]
  exact hm

/-- Uniform conditional density bounds also survive measurable coarsening. -/
theorem coarsen_joint_bound (P : Measure (Γ × (Fin n → ℝ)))
    [IsProbabilityMeasure P] (f : Γ → Δ) (hf : Measurable f) (B : ℝ)
    (hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B)) :
    P.map (Prod.map f id) ≤ ((P.map (Prod.map f id)).fst.prod volume).withDensity
      (fun _ => ENNReal.ofReal B) := by
  have hmap : Measurable (Prod.map f id : Γ × (Fin n → ℝ) → Δ × (Fin n → ℝ)) :=
    hf.prodMap measurable_id
  have hfst : (P.map (Prod.map f id)).fst = P.fst.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst hmap, Measure.fst,
      Measure.map_map hf measurable_fst]
    rfl
  have hm := Measure.map_mono hdom hmap
  rw [withDensity_const, Measure.map_smul _ hmap.aemeasurable,
    ← Measure.map_prod_map P.fst volume hf measurable_id, Measure.map_id] at hm
  rw [hfst, withDensity_const]
  exact hm

/-- A shift depending on the finer conditioning variable, followed by
coarsening, can only increase Gaussian-reference conditional entropy when
the original conditional densities are uniformly bounded and both the
original and shifted outputs have finite coordinate second moments. -/
theorem conditional_shift_coarsen_entropy (P : Measure (Γ × (Fin n → ℝ)))
    [IsProbabilityMeasure P] (b : Γ → Fin n → ℝ) (hb : Measurable b)
    (f : Γ → Δ) (hf : Measurable f) (B : ℝ) (hB : 0 < B)
    (hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B))
    (hP : ∀ i, Integrable (fun z => (z.2 i)^2) P)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate P b)) :
    conditionalReferenceEntropy P (vectorGaussian (0 : Fin n → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) ≤
    conditionalReferenceEntropy ((conditionalTranslate P b).map (Prod.map f id))
      (vectorGaussian (0 : Fin n → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) := by
  let T := conditionalTranslate P b
  have hmap : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  letI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hKP := conditionalReferenceKL_standard_ne_top_of_joint_bound P B hB hdom hP
  have hKT := conditionalReferenceKL_standard_ne_top_of_joint_bound T B hB
    (conditionalTranslate_joint_bound P b hb B hdom) hT
  rw [← conditionalTranslate_referenceEntropy P b hb hP hT hKP hKT]
  exact conditionalReferenceEntropy_coarsen T (vectorGaussian (0 : Fin n → ℝ) 1)
    (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) f hf hKT

open Lean in
run_cmd do
  for decl in #[``map_conditional_shift_prod, ``conditionalTranslate_joint_bound, ``coarsen_joint_bound, ``conditional_shift_coarsen_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
