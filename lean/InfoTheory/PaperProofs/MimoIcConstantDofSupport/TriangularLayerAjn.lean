import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnComplete
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem triangular_layer_ajn {k j m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : Fin j → ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ q : Fin j, ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ q t, Measurable (b q t)) (t : Fin n)
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry (fun q => A q t) d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (hmom : ∀ i u a, Integrable (fun x => (x t u a)^2) (μ i))
    (hshift : ∀ q u a, Integrable (fun γ => (b q t γ u a)^2)
      (Measure.pi (fun i => (layerLatentPast r (μ i) v t).fst))) :
    (∑ i, d i * conditionalReferenceEntropy (layerPastJoint r (smoothedLayerLaw r (μ i) v) t)
      (Measure.pi (fun _ : Fin m => vectorGaussian (0 : Fin (r t.val) → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin (r t.val) → ℝ) 1 x)))) ≤
    (m : ℝ) * ajnLayerConstant (fun q => A q t) d c hgeom hAJN +
      ∑ q, c q * conditionalReferenceEntropy
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ)
        (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)) t)
      (Measure.pi (fun _ : Fin m => vectorGaussian (0 : Fin (s t.val) → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin (s t.val) → ℝ) 1 x))) := by
  let R := fun i => layerLatentPast r (μ i) v t
  haveI : ∀ i, IsProbabilityMeasure (R i) := fun _ => inferInstance
  have hr (i : Fin k) (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) (R i) :=
    layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i u a)
  let F := fun q x => ((),triangularPrefix r s t (A q) (b q) x)
  have hF (q : Fin j) : Measurable (F q) := by
    have hA (p : Fin n) : Measurable (A q p) := (A q p).continuous_of_finiteDimensional.measurable
    have hbq (p : Fin n) : Measurable (b q p) := hb q p
    unfold F triangularPrefix
    fun_prop
  have h := smoothed_block_ajn (fun q => A q t) d c hgeom hAJN R v hv hr
    (fun q => b q t) (fun q => hb q t) F hF hshift
  have hp (i : Fin k) : layerPastJoint r (smoothedLayerLaw r (μ i) v) t = smoothedBlockJoint (R i) v :=
    smoothedLayerLaw_past_factor r (μ i) v t
  have ho (q : Fin j) : dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ)
      (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)) t =
      receiverBlockJoint (fun i => smoothedBlockJoint (R i) v) (A q t) (b q t) (F q) := by
    rw [triangularReceiver_past_eq r s _ (A q) (b q) (hb q) t]
    congr 2
    funext i
    change layerPastJoint r (smoothedLayerLaw r (μ i) v) t = smoothedBlockJoint (R i) v
    exact hp i
  simpa only [hp,ho] using h

open Lean in
run_cmd do
  for decl in #[``triangular_layer_ajn] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
