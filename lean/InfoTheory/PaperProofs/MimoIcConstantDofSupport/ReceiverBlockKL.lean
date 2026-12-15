import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TimewiseLinear
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockReceiver
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftKL

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal
variable {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ] {k n r s : ℕ}

/-- The actual shifted and coarsened receiver block has finite conditional
Gaussian reference KL under finite signal and shift second moments. -/
theorem receiverSmoothedBlock_conditionalKL_ne_top
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (hL : Function.Surjective L)
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : Measurable b)
    (f : (Fin k → Γ) → Δ) (hf : Measurable f)
    (hR : ∀ i t j, Integrable (fun p => (p.2 t j)^2) (R i))
    (hb2 : ∀ t j, Integrable (fun γ => (b γ t j)^2) (Measure.pi fun i => (R i).fst)) :
    conditionalReferenceKL (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f)
      (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1) ≠ ⊤ := by
  let e := blockUnflatten n r
  let o := blockUnflatten n s
  let F : Fin k → Measure (Γ × (Fin (n*r) → ℝ)) := fun i => (R i).map (Prod.map id e.symm)
  have hFmeas : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : ∀ i, IsProbabilityMeasure (F i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff hFmeas.aemeasurable).mpr inferInstance
  have hF (i : Fin k) (u : Fin (n*r)) : Integrable (fun p => (p.2 u)^2) (F i) := by
    apply (integrable_map_measure (g := fun p : Γ × (Fin (n*r) → ℝ) => (p.2 u)^2)
      (by fun_prop) hFmeas.aemeasurable).mpr
    simpa only [Function.comp_def, Prod.map_snd, e, blockFlatten_apply] using
      hR i (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  let A := timewiseLinear (n := n) L
  let D := blockOutputFlat A
  have hD : Function.Surjective D := blockOutputFlat_surjective A (timewiseLinear_surjective L hL)
  let S : Fin k → Measure (Γ × (Fin (n*r) → ℝ)) := fun i => varianceSmoothedJoint (F i) v
  let P := usersOutputJoint S D
  have hDmeas : Measurable D := D.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure P := usersOutputJoint_probability S D hDmeas
  have hSm (i : Fin k) (u : Fin (n*r)) : Integrable (fun p => (p.2 u)^2) (S i) :=
    varianceJoint_coordinate_sq_integrable (F i) v u (hF i u)
  have hP (u : Fin (n*s)) : Integrable (fun p : (Fin k → Γ) × (Fin (n*s) → ℝ) => (p.2 u)^2) P := by
    apply (integrable_map_measure (g := fun x : Fin (n*s) → ℝ => (x u)^2)
      (show AEStronglyMeasurable (fun x : Fin (n*s) → ℝ => (x u)^2) _ from
        (show Measurable (fun x : Fin (n*s) → ℝ => (x u)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp
    exact usersOutputJoint_coordinate_sq S D hSm u
  obtain ⟨B,hB,hbound⟩ := usersSmoothedOutput_joint_bound F v hv D hD
  have hfst : P.fst = Measure.pi (fun i => (R i).fst) := by
    have hPfst : P.fst = (usersJoint S).fst := by
      unfold P usersOutputJoint Measure.fst
      rw [Measure.map_map measurable_fst (measurable_id.prodMap hDmeas)]
      rfl
    rw [hPfst, usersJoint_fst]
    congr 1
    funext i
    have hSfst : (S i).fst = (F i).fst := by
      rw [show S i = varianceSmoothedJoint (F i) v from rfl,
        varianceSmoothedJoint_eq_compProd, Measure.fst_compProd]
    rw [hSfst]
    unfold F Measure.fst
    rw [Measure.map_map measurable_fst hFmeas]
    rfl
  let bflat : (Fin k → Γ) → Fin (n*s) → ℝ := fun γ => o.symm (b γ)
  have hbflat : Measurable bflat := o.symm.measurable.comp hb
  have hbflat2 (u : Fin (n*s)) : Integrable (fun γ => (bflat γ u)^2) P.fst := by
    rw [hfst]
    simpa only [bflat, o, blockFlatten_apply] using
      hb2 (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have hk := conditionalTranslate_coarsen_kl_ne_top P bflat hbflat f hf B hB hbound hP hbflat2
  have hS : (fun i => smoothedBlockJoint (R i) v) = fun i => (S i).map (Prod.map id e) := by
    funext i
    exact smoothedBlockJoint_unflatten (R i) v
  have hbase : usersOutputJoint (fun i => smoothedBlockJoint (R i) v) A =
      P.map (Prod.map id o) := by
    rw [hS, usersOutputJoint_map_inputs S e e.measurable A A.continuous_of_finiteDimensional.measurable,
      usersOutputJoint_map_output S D hDmeas o o.measurable]
    congr 1
    funext x
    change A (fun i => e (x i)) = o (o.symm (A (fun i => e (x i))))
    exact (o.apply_symm_apply _).symm
  have hreceiver : receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f =
      ((conditionalTranslate P bflat).map (Prod.map f id)).map (Prod.map id o) := by
    have hmap : Measurable (fun z : (Fin k → Γ) × (Fin n → Fin s → ℝ) => (f z.1,z.2+b z.1)) := by fun_prop
    have heq : receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f =
        (usersOutputJoint (fun i => smoothedBlockJoint (R i) v) A).map
          (fun z => (f z.1,z.2+b z.1)) := by
      unfold receiverBlockJoint usersOutputJoint usersJoint
      rw [Measure.map_map hmap (measurable_id.prodMap A.continuous_of_finiteDimensional.measurable),
        Measure.map_map (by fun_prop) (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable]
      congr 1
    rw [heq,hbase, Measure.map_map hmap (measurable_id.prodMap o.measurable)]
    unfold conditionalTranslate
    rw [Measure.map_map (hf.prodMap measurable_id) (by fun_prop),
      Measure.map_map (measurable_id.prodMap o.measurable) (by fun_prop)]
    congr 1
    funext z
    ext
    · rfl
    · simp [bflat,o, blockUnflatten_apply, blockFlatten_apply]
  have htrans : Measurable (fun z : (Fin k → Γ) × (Fin (n*s) → ℝ) => (z.1,z.2+bflat z.1)) := by fun_prop
  haveI : IsProbabilityMeasure (conditionalTranslate P bflat) :=
    (Measure.isProbabilityMeasure_map_iff htrans.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ((conditionalTranslate P bflat).map (Prod.map f id)) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMap measurable_id).aemeasurable).mpr inferInstance
  rw [hreceiver, ← blockUnflatten_gaussian (n := n) (r := s) 1,
    conditionalReferenceKL_output_equiv]
  exact hk

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``receiverSmoothedBlock_conditionalKL_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "receiverSmoothedBlock_conditionalKL_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
