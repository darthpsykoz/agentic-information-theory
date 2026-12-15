import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjn

/-! Moment-to-reference-cost bounds for smoothed blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem blockPast_integrable_iff {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
    {n : ℕ} (P : Measure (Γ × (Fin n → E))) (t : Fin n)
    (c : E → ℝ) (hc : Measurable c) :
    Integrable (fun z => c z.2) (blockPastJoint P t) ↔ Integrable (fun z => c (z.2 t)) P := by
  unfold blockPastJoint
  exact integrable_map_measure (hc.comp measurable_snd).aestronglyMeasurable (by fun_prop)

theorem smoothedBlock_coordinate_sq {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin n) (a : Fin r)
    (hR : Integrable (fun z => (z.2 t a)^2) R) :
    Integrable (fun z => (z.2 t a)^2) (smoothedBlockJoint R v) := by
  apply (blockPast_integrable_iff (smoothedBlockJoint R v) t (fun x => (x a)^2) (by fun_prop)).mp
  rw [smoothedBlockJoint_past_factor]
  exact varianceJoint_coordinate_sq_integrable (latentPastJoint R v t) v a
    (latentPastJoint_coordinate_sq_integrable R v t a hR)

theorem smoothedBlock_reference_cost {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin n) (hR : ∀ a, Integrable (fun z => (z.2 t a)^2) R) :
    Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 (z.2 t)))
      (smoothedBlockJoint R v) := by
  simp_rw [standard_vector_gaussian_log_density]
  exact integrable_finsetSum _ (fun a _ => (integrable_const _).add
    ((smoothedBlock_coordinate_sq R v t a (hR a)).div_const _))

/-- The receiver's shifted current output has finite second moments under
finite input and conditioning-dependent shift moments. -/
theorem receiverBlock_coordinate_sq {k n r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (t : Fin n) (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : Measurable b)
    (f : (Fin k → Γ) → Δ) (hf : Measurable f)
    (hR : ∀ i a, Integrable (fun z => (z.2 t a)^2) (R i))
    (hb2 : ∀ a, Integrable (fun γ => (receiverCurrentShift t b γ a)^2)
      (usersOutputJoint (fun i => varianceSmoothedJoint (latentPastJoint (R i) v t) v) L).fst) :
    ∀ a, Integrable (fun z => (z.2 t a)^2)
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f) := by
  let P := fun i => smoothedBlockJoint (R i) v
  let U := fun i => latentPastJoint (R i) v t
  let S := fun i => varianceSmoothedJoint (U i) v
  let O := usersOutputJoint S L
  haveI : ∀ i, IsProbabilityMeasure (P i) := fun _ => inferInstance
  haveI : ∀ i, IsProbabilityMeasure (U i) := fun _ => inferInstance
  haveI : ∀ i, IsProbabilityMeasure (S i) := fun _ => inferInstance
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure O := usersOutputJoint_probability S L hL
  have hs (i : Fin k) (a : Fin r) : Integrable (fun z => (z.2 a)^2) (S i) :=
    varianceJoint_coordinate_sq_integrable (U i) v a
      (latentPastJoint_coordinate_sq_integrable (R i) v t a (hR i a))
  have ho (a : Fin s) : Integrable (fun z => (z.2 a)^2) O := by
    apply (integrable_map_measure
      (show AEStronglyMeasurable (fun x : Fin s → ℝ => (x a)^2) _ from
        (show Measurable (fun x : Fin s → ℝ => (x a)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mp
    exact usersOutputJoint_coordinate_sq S L hs a
  have hbs : Measurable (receiverCurrentShift (r := r) t b) := by
    unfold receiverCurrentShift; fun_prop
  have hfs : Measurable (receiverPastCoarsen t L b f) := by
    unfold receiverPastCoarsen; fun_prop
  have hp (i : Fin k) : blockPastJoint (P i) t = S i := smoothedBlockJoint_past_factor (R i) v t
  have he : blockPastJoint (receiverBlockJoint P L b f) t =
      (conditionalTranslate O (receiverCurrentShift t b)).map
        (Prod.map (receiverPastCoarsen t L b f) id) := by
    rw [receiverBlock_past_eq P L b hb f hf t]
    simp_rw [hp]
    rfl
  intro a
  apply (blockPast_integrable_iff (receiverBlockJoint P L b f) t (fun x => (x a)^2) (by fun_prop)).mp
  rw [he]
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun z : (Δ × (Fin t.val → Fin s → ℝ)) × (Fin s → ℝ) => (z.2 a)^2) _ from
      (show Measurable (fun z : (Δ × (Fin t.val → Fin s → ℝ)) × (Fin s → ℝ) => (z.2 a)^2) by fun_prop).aestronglyMeasurable)
    (hfs.prodMap measurable_id).aemeasurable).mpr
  exact conditionalTranslate_coordinate_sq O (receiverCurrentShift t b) hbs ho hb2 a

/-- Gaussian reference cost is integrable for the shifted receiver output. -/
theorem receiverBlock_reference_cost {k n r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (t : Fin n) (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : Measurable b)
    (f : (Fin k → Γ) → Δ) (hf : Measurable f)
    (hR : ∀ i a, Integrable (fun z => (z.2 t a)^2) (R i))
    (hb2 : ∀ a, Integrable (fun γ => (receiverCurrentShift t b γ a)^2)
      (usersOutputJoint (fun i => varianceSmoothedJoint (latentPastJoint (R i) v t) v) L).fst) :
    Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 (z.2 t)))
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hm : Measurable (fun z : Fin k → Γ × (Fin n → Fin r → ℝ) =>
      (f (fun i => (z i).1), fun t => L (fun i => (z i).2 t) + b (fun i => (z i).1) t)) := by fun_prop
  letI : IsProbabilityMeasure (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) L b f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  simp_rw [standard_vector_gaussian_log_density]
  exact integrable_finsetSum _ (fun a _ => (integrable_const _).add
    ((receiverBlock_coordinate_sq R v t L b hb f hf hR hb2 a).div_const _))

open Lean in
run_cmd do
  for decl in #[``blockPast_integrable_iff, ``smoothedBlock_coordinate_sq, ``smoothedBlock_reference_cost, ``receiverBlock_coordinate_sq, ``receiverBlock_reference_cost] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
