import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalEntropyLower

/-! Lower bounds on the actual smoothed conditional layer entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- A nonnegative per-time lower-bound constant depending only on the layer
width and smoothing variance. -/
def layerEntropyLowerConstant (r : ℕ) (v : ℝ≥0) : ℝ :=
  (r : ℝ) * |Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)|

/-- The physical conditional input layer has a lower bound linear in block
length, with no dependence on input distribution or power. -/
theorem triangular_input_entropy_lower {m n : ℕ} (r : ℕ → ℕ)
    (μ : Measure (LayerBlocks r m n)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v ≠ 0)
    (t : Fin n) (hmom : ∀ u a, Integrable (fun x => (x t u a)^2) μ) :
    -(m : ℝ)*layerEntropyLowerConstant (r t.val) v ≤
      triangularInputLayerEntropy r (smoothedLayerLaw r μ v) t := by
  let R := layerLatentPast r μ v t
  let P := layerPastJoint r (smoothedLayerLaw r μ v) t
  haveI : IsProbabilityMeasure R := inferInstance
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hR (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) R :=
    layerLatentPast_coordinate_sq_integrable r μ v t u a (hmom u a)
  have he : P = smoothedBlockJoint R v := smoothedLayerLaw_past_factor r μ v t
  have hm (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) P := by
    rw [he]
    exact smoothedBlock_coordinate_sq R v u a (hR u a)
  have hk : conditionalReferenceKL P (layerGaussianReference r m t.val) ≠ ⊤ := by
    rw [he]
    exact smoothedBlockJoint_conditionalKL_ne_top R v hv hR
  have href : conditionalReferenceEntropy P (layerGaussianReference r m t.val)
      (layerGaussianCost r m t.val) = triangularInputLayerEntropy r (smoothedLayerLaw r μ v) t := by
    simpa [triangularInputLayerEntropy,P] using layer_conditional_canonical_entropy r m t.val P hm hk
  have hl := smoothedBlock_referenceEntropy_lower R v hv hR
  rw [← he] at hl
  change -Real.log (gaussianDensityCeiling (m * r t.val) v) ≤
    conditionalReferenceEntropy P (layerGaussianReference r m t.val) (layerGaussianCost r m t.val) at hl
  rw [href] at hl
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)))
    (show 0 ≤ (m : ℝ)*(r t.val : ℝ) by positivity)
  unfold gaussianDensityCeiling at hl
  rw [Real.log_pow] at hl
  push_cast at hl
  unfold layerEntropyLowerConstant
  nlinarith

open Lean in
run_cmd do
  for decl in #[``triangular_input_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
