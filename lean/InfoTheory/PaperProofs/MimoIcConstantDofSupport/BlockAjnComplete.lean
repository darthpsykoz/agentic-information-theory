import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnMoments

/-! Finite-block AJN for actual shifted and coarsened receiver outputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- For independent finite-moment user blocks with nondegenerate independent
Gaussian smoothing, the AJN layer inequality extends to the whole block,
even when each receiver's output is shifted by a function of the user
conditioning variables and conditioned on any measurable coarsening. -/
theorem smoothed_block_ajn {k j n r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ i t a, Integrable (fun p => (p.2 t a)^2) (R i))
    (b : Fin j → (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : ∀ q, Measurable (b q))
    (f : Fin j → (Fin k → Γ) → Δ) (hf : ∀ q, Measurable (f q))
    (hb2 : ∀ q t a, Integrable (fun γ => (b q γ t a)^2) (Measure.pi (fun i => (R i).fst))) :
    (∑ i, d i * conditionalReferenceEntropy (smoothedBlockJoint (R i) v)
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)))) ≤
    (n : ℝ) * ajnLayerConstant L d c hgeom hAJN +
      ∑ q, c q * conditionalReferenceEntropy
      (receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) (L q) (b q) (f q))
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 x))) := by
  have hshift (t : Fin n) (q : Fin j) (a : Fin s) :=
    receiverCurrentShift_moments R v t (L q) (b q) (hb q) a (hb2 q t a)
  apply smoothed_block_ajn_of_costs L d c hgeom hAJN R v hv hR b hb f hf hshift
  · intro i t
    exact smoothedBlock_reference_cost (R i) v t (hR i t)
  · intro q t
    exact receiverBlock_reference_cost R v t (L q) (b q) (hb q) (f q) (hf q)
      (fun i a => hR i t a) (hshift t q)
  · intro q
    exact receiverSmoothedBlock_conditionalKL_ne_top R v hv (L q) (hgeom.2.2.2.2.2.1 q)
      (b q) (hb q) (f q) (hf q) hR (hb2 q)

open Lean in
run_cmd do
  for decl in #[``smoothed_block_ajn] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
