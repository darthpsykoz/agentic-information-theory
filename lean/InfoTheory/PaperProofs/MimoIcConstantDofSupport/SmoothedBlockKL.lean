import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKLFinite

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}

@[simp] theorem blockFlatten_apply (x : Fin n → Fin r → ℝ) (u : Fin (n*r)) :
    (blockUnflatten n r).symm x u = x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
  apply congrFun (show (blockUnflatten n r).symm x = _ from ?_) u
  apply (blockUnflatten n r).injective
  ext i j
  have h := congrFun (congrFun ((blockUnflatten n r).apply_symm_apply x) i) j
  simpa only [blockUnflatten_apply, Equiv.symm_apply_apply] using h

theorem smoothedBlockJoint_unflatten (R : Measure (Γ × (Fin n → Fin r → ℝ)))
    [IsProbabilityMeasure R] (v : ℝ≥0) :
    let Rflat := R.map (Prod.map id (blockUnflatten n r).symm)
    smoothedBlockJoint R v = (varianceSmoothedJoint Rflat v).map
      (Prod.map id (blockUnflatten n r)) := by
  dsimp only
  let e := blockUnflatten n r
  let E := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Γ) e
  let Rflat := R.map E.symm
  have hR : Rflat.map E = R := by
    dsimp [Rflat]
    rw [Measure.map_map E.measurable E.symm.measurable]
    simp
  have hG := blockUnflatten_gaussian (n := n) (r := r) v
  have hprod : R.prod (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v) =
      (Rflat.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)).map (Prod.map E e) := by
    rw [← hR, ← hG, Measure.map_prod_map Rflat _ E.measurable e.measurable]
  unfold smoothedBlockJoint varianceSmoothedJoint
  change _ = ((Rflat.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)).map _).map (Prod.map id e)
  rw [hprod, Measure.map_map (by fun_prop) (E.measurable.prodMap e.measurable),
    Measure.map_map (measurable_id.prodMap e.measurable) (by fun_prop)]
  congr 1
  funext z
  ext
  · rfl
  · simp [E,e, blockUnflatten_apply]
    exact blockUnflatten_apply _ _ _

theorem smoothedBlockJoint_conditionalKL_ne_top (R : Measure (Γ × (Fin n → Fin r → ℝ)))
    [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (hR : ∀ t i, Integrable (fun p => (p.2 t i)^2) R) :
    conditionalReferenceKL (smoothedBlockJoint R v)
      (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1) ≠ ⊤ := by
  let e := blockUnflatten n r
  let Rflat := R.map (Prod.map id e.symm)
  have hmeas : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : IsProbabilityMeasure Rflat := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hflat (u : Fin (n*r)) : Integrable (fun p : Γ × (Fin (n*r) → ℝ) => (p.2 u)^2) Rflat := by
    apply (integrable_map_measure (g := fun p : Γ × (Fin (n*r) → ℝ) => (p.2 u)^2)
      (by fun_prop) hmeas.aemeasurable).mpr
    simpa only [Function.comp_def, Prod.map_snd, e, blockFlatten_apply] using
      hR (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have h := varianceSmoothedConditionalReferenceKL_standard_ne_top Rflat v hv hflat
  rw [smoothedBlockJoint_unflatten, ← blockUnflatten_gaussian (n := n) (r := r) 1,
    conditionalReferenceKL_output_equiv]
  exact h

open Lean in
run_cmd do
  for decl in #[``blockFlatten_apply, ``smoothedBlockJoint_unflatten, ``smoothedBlockJoint_conditionalKL_ne_top] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
