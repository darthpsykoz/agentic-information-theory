import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnSum
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockKL

/-! Finite-block shifted AJN inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem smoothed_block_ajn_of_costs {k j n r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ i t a, Integrable (fun p => (p.2 t a)^2) (R i))
    (b : Fin j → (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : ∀ j, Measurable (b j))
    (f : Fin j → (Fin k → Γ) → Δ) (hf : ∀ j, Measurable (f j))
    (hb2 : ∀ (t : Fin n) (j : Fin j) a,
      Integrable (fun γ => (receiverCurrentShift t (b j) γ a)^2)
        (usersOutputJoint (fun i => varianceSmoothedJoint (latentPastJoint (R i) v t) v) (L j)).fst)
    (hPi : ∀ i t, Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 (z.2 t)))
      (smoothedBlockJoint (R i) v))
    (hTi : ∀ j t, Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 (z.2 t)))
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) (L j) (b j) (f j)))
    (hTk : ∀ j, conditionalReferenceKL
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) (L j) (b j) (f j))
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1)) ≠ ⊤) :
    (∑ i, d i * conditionalReferenceEntropy (smoothedBlockJoint (R i) v)
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)))) ≤
    (n : ℝ) * ajnLayerConstant L d c hgeom hAJN +
      ∑ j, c j * conditionalReferenceEntropy
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) (L j) (b j) (f j))
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 x))) := by
  let P := fun i => smoothedBlockJoint (R i) v
  let T := fun j => receiverBlockJoint P (L j) (b j) (f j)
  haveI : ∀ i, IsProbabilityMeasure (P i) := fun _ => inferInstance
  have hout (q : Fin j) : Measurable (fun z : Fin k → Γ × (Fin n → Fin r → ℝ) =>
      (f q (fun i => (z i).1), fun t => L q (fun i => (z i).2 t) + b q (fun i => (z i).1) t)) := by
    have hL : Measurable (L q) := (L q).continuous_of_finiteDimensional.measurable
    have hbj := hb q
    have hfj := hf q
    fun_prop
  haveI : ∀ q, IsProbabilityMeasure (T q) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (hout q).aemeasurable).mpr inferInstance
  apply sum_conditional_block_layers P T d c (ajnLayerConstant L d c hgeom hAJN) hPi hTi
    (fun i => smoothedBlockJoint_conditionalKL_ne_top (R i) v hv (hR i)) hTk
  intro t
  let U := fun i => latentPastJoint (R i) v t
  haveI : ∀ i, IsProbabilityMeasure (U i) := fun _ => inferInstance
  have hu (i : Fin k) (a : Fin r) : Integrable (fun z => (z.2 a)^2) (U i) :=
    latentPastJoint_coordinate_sq_integrable (R i) v t a (hR i t a)
  have hbs (q : Fin j) : Measurable (receiverCurrentShift (r := r) t (b q)) := by
    unfold receiverCurrentShift; have hh := hb q; fun_prop
  have hfs (q : Fin j) : Measurable (receiverPastCoarsen t (L q) (b q) (f q)) := by
    unfold receiverPastCoarsen
    have hh := hb q
    have hg := hf q
    have hL : Measurable (L q) := (L q).continuous_of_finiteDimensional.measurable
    fun_prop
  have h := ajn_smoothed_shifted_layer L d c hgeom hAJN U v hv hu
    (fun q => receiverCurrentShift t (b q)) hbs
    (fun q => receiverPastCoarsen t (L q) (b q) (f q)) hfs (hb2 t)
  have hp (i : Fin k) : blockPastJoint (P i) t = varianceSmoothedJoint (U i) v :=
    smoothedBlockJoint_past_factor (R i) v t
  have ht (q : Fin j) : blockPastJoint (T q) t =
      (conditionalTranslate (usersOutputJoint (fun i => varianceSmoothedJoint (U i) v) (L q))
        (receiverCurrentShift t (b q))).map (Prod.map (receiverPastCoarsen t (L q) (b q) (f q)) id) := by
    rw [show T q = receiverBlockJoint P (L q) (b q) (f q) from rfl,
      receiverBlock_past_eq P (L q) (b q) (hb q) (f q) (hf q) t]
    simp_rw [hp]
  simpa only [hp,ht] using h

open Lean in
run_cmd do
  for decl in #[``smoothed_block_ajn_of_costs] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
