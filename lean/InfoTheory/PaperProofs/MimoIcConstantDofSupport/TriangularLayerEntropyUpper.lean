import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerLatentEnergy

/-! Upper power bounds on actual smoothed conditional layer entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- The layer entropy has the real-dimension half-log-power coefficient,
including empty and zero-width blocks. -/
theorem triangular_input_entropy_upper {m n : ℕ} (r : ℕ → ℕ)
    (μ : Measure (LayerBlocks r m n)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v ≠ 0)
    (power : ℝ) (hp : 1 ≤ power) (t : Fin n)
    (hmom : ∀ u a, Integrable (fun x => (x t u a)^2) μ)
    (henergy : (∫ x, ∑ u : Fin m, ∑ a : Fin (r t.val), (x t u a)^2 ∂μ) ≤ (m : ℝ)*power) :
    triangularInputLayerEntropy r (smoothedLayerLaw r μ v) t ≤
      (m : ℝ) * (((r t.val : ℝ)/2)*Real.log power +
        ((r t.val : ℝ)/2)*Real.log (2*Real.pi) + 1 + r t.val*(v : ℝ)) := by
  let R := layerLatentPast r μ v t
  let P := layerPastJoint r (smoothedLayerLaw r μ v) t
  haveI : IsProbabilityMeasure R := inferInstance
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hR (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) R :=
    layerLatentPast_coordinate_sq_integrable r μ v t u a (hmom u a)
  have hE : (∫ z, ∑ u : Fin m, ∑ a : Fin (r t.val), (z.2 u a)^2 ∂R) ≤ (m : ℝ)*power := by
    rw [show R = layerLatentPast r μ v t from rfl,layerLatentPast_energy_eq]
    exact henergy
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
  have hh := smoothedBlock_referenceEntropy_upper R v hv power hp hR hE
  rw [← he] at hh
  change conditionalReferenceEntropy P (layerGaussianReference r m t.val) (layerGaussianCost r m t.val) ≤ _ at hh
  rw [href] at hh
  exact hh

open Lean in
run_cmd do
  for decl in #[``triangular_input_entropy_upper] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
