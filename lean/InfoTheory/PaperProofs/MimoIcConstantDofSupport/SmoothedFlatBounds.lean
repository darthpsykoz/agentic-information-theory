import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftBlock
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnCosts

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- Gaussian smoothing gives finite flattened coordinate moments. -/
theorem smoothedBlock_flat_moments {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hm : ∀ t i, Integrable (fun z => (z.2 t i)^2) R) :
    ∀ i, Integrable (fun z => (z.2 i)^2)
      ((smoothedBlockJoint R v).map (Prod.map id (blockUnflatten n r).symm)) := by
  intro i
  have hf : Measurable (Prod.map id (blockUnflatten n r).symm :
      Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap (blockUnflatten n r).symm.measurable
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun z : Γ × (Fin (n*r) → ℝ) => (z.2 i)^2) _ from
      (show Measurable (fun z : Γ × (Fin (n*r) → ℝ) => (z.2 i)^2) by fun_prop).aestronglyMeasurable)
    hf.aemeasurable).2
  simpa only [Function.comp_def,Prod.map_snd,blockFlatten_apply] using
    smoothedBlock_coordinate_sq R v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      (hm _ _)

/-- Gaussian smoothing gives finite conditional KL after flattening. -/
theorem smoothedBlock_flat_conditionalKL {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (hm : ∀ t i, Integrable (fun z => (z.2 t i)^2) R) :
    conditionalReferenceKL ((smoothedBlockJoint R v).map (Prod.map id (blockUnflatten n r).symm))
      (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := by
  let e := blockUnflatten n r
  have h := smoothedBlockJoint_conditionalKL_ne_top R v hv hm
  have he := conditionalReferenceKL_output_equiv
    (smoothedBlockJoint R v) (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) e.symm
  have hq : (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)).map e.symm =
      vectorGaussian (0 : Fin (n*r) → ℝ) 1 := by
    rw [← blockUnflatten_gaussian (n := n) (r := r) 1, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [hq] at he
  rw [he]
  exact h

/-- The flattened smoothed output has finite standard-Gaussian KL and moments. -/
theorem smoothedBlock_flat_marginal_bounds {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (hm : ∀ t i, Integrable (fun z => (z.2 t i)^2) R) :
    let V := (smoothedBlockJoint R v).snd.map (blockUnflatten n r).symm
    (∀ i, Integrable (fun x => (x i)^2) V) ∧
      klDiv V (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := by
  let e := blockUnflatten n r
  let U := (smoothedBlockJoint R v).map (Prod.map id e.symm)
  have hme : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr inferInstance
  have hs : U.snd = (smoothedBlockJoint R v).snd.map e.symm := by
    rw [Measure.snd, Measure.map_map measurable_snd hme, Measure.snd,
      Measure.map_map e.symm.measurable measurable_snd]
    rfl
  have hcond := smoothedBlock_flat_conditionalKL R v hv hm
  have hchain := jointMutualInformation_add_klDiv_output U (vectorGaussian (0 : Fin (n*r) → ℝ) 1)
  change jointMutualInformation U + klDiv U.snd (vectorGaussian (0 : Fin (n*r) → ℝ) 1) =
    conditionalReferenceKL U (vectorGaussian (0 : Fin (n*r) → ℝ) 1) at hchain
  have hk : klDiv U.snd (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := by
    intro ht
    rw [ht,add_top] at hchain
    exact hcond hchain.symm
  constructor
  · intro i
    rw [← hs]
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin (n*r) → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin (n*r) → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).2
    exact smoothedBlock_flat_moments R v hm i
  · rw [← hs]
    exact hk

open Lean in
run_cmd do
  for decl in #[``smoothedBlock_flat_moments, ``smoothedBlock_flat_conditionalKL, ``smoothedBlock_flat_marginal_bounds] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
