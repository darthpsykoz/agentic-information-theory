import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerEntropyBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularVariableWeights

/-! Triangular layer inequality in canonical differential entropies. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 1200000

/-- Differential entropy of an unequal-width tuple in product Lebesgue coordinates. -/
def triangularOutputEntropy {m n : ℕ} (s : ℕ → ℕ) (μ : Measure (LayerBlocks s m n)) : ℝ :=
  canonicalDensityEntropy (Measure.pi (fun t : Fin n => Measure.pi (fun _ : Fin m =>
    (volume : Measure (Fin (s t.val) → ℝ))))) μ

/-- Conditional differential entropy of a layer given its actual preceding layers. -/
def triangularInputLayerEntropy {m n : ℕ} (r : ℕ → ℕ) (μ : Measure (LayerBlocks r m n))
    [IsProbabilityMeasure μ] (t : Fin n) : ℝ := by
  letI : IsProbabilityMeasure (layerPastJoint r μ t) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact ∫ γ, canonicalDensityEntropy (Measure.pi (fun _ : Fin m =>
    (volume : Measure (Fin (r t.val) → ℝ)))) ((layerPastJoint r μ t).condKernel γ)
    ∂(layerPastJoint r μ t).fst

/-- Receiver output law, without the auxiliary unit conditioning coordinate. -/
def triangularOutputLaw {k m n : ℕ} (r s : ℕ → ℕ) (μ : Fin k → Measure (LayerBlocks r m n))
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ) :
    Measure (LayerBlocks s m n) := (Measure.pi μ).map (triangularOutput r s A b)

/-- The layered AJN bound in canonical joint and conditional differential entropy. -/
theorem triangular_layers_canonical_ajn {k j m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : Fin j → ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ q : Fin j, ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ q t, Measurable (b q t))
    (d : Fin n → Fin k → ℝ) (c : Fin j → ℝ) (hgeom : ∀ t, AjnLayerGeometry (fun q => A q t) (d t) c)
    (hAJN : Ajn2022FiniteRealLayer)
    (hmom : ∀ i t u a, Integrable (fun x => (x t u a)^2) (μ i))
    (hshift : ∀ t q u a, Integrable (fun γ => (b q t γ u a)^2)
      (Measure.pi (fun i => (layerLatentPast r (μ i) v t).fst))) :
    (∑ t : Fin n, ∑ i, d t i * triangularInputLayerEntropy r (smoothedLayerLaw r (μ i) v) t) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) (d t) c (hgeom t) hAJN) +
      ∑ q, c q * triangularOutputEntropy s (triangularOutputLaw r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)) := by
  let S := fun i => smoothedLayerLaw r (μ i) v
  let O := fun q => triangularOutputLaw r s S (A q) (b q)
  let T := fun q => triangularReceiverJoint r s S (A q) (b q)
  have hmap (q : Fin j) : Measurable (triangularOutput r s (A q) (b q)) := by
    have hA (t : Fin n) : Measurable (A q t) := (A q t).continuous_of_finiteDimensional.measurable
    have hbq (t : Fin n) : Measurable (b q t) := hb q t
    unfold triangularOutput layerRestriction
    fun_prop
  haveI : ∀ q, IsProbabilityMeasure (O q) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (hmap q).aemeasurable).mpr inferInstance
  have hT (q : Fin j) : T q = unitReferenceJoint (O q) := by
    unfold T O triangularReceiverJoint triangularOutputLaw unitReferenceJoint
    rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (hmap q)]
    rfl
  haveI : ∀ q, IsProbabilityMeasure (T q) := fun q => (hT q).symm ▸ inferInstance
  have hin (i : Fin k) (t : Fin n) :
      conditionalReferenceEntropy (layerPastJoint r (S i) t) (layerGaussianReference r m t.val)
        (layerGaussianCost r m t.val) = triangularInputLayerEntropy r (S i) t := by
    let U := layerLatentPast r (μ i) v t
    let P := layerPastJoint r (S i) t
    haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have he : P = smoothedBlockJoint U v := smoothedLayerLaw_past_factor r (μ i) v t
    have hk : conditionalReferenceKL P (layerGaussianReference r m t.val) ≠ ⊤ := by
      rw [he]
      exact smoothedBlockJoint_conditionalKL_ne_top U v hv (fun u a =>
        layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i t u a))
    have hm (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) P := by
      rw [he]
      exact smoothedBlock_coordinate_sq U v u a
        (layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i t u a))
    simpa [triangularInputLayerEntropy, P] using layer_conditional_canonical_entropy r m t.val P hm hk
  have hout (q : Fin j) :
      conditionalReferenceEntropy (T q) (Measure.pi (fun t : Fin n => layerGaussianReference s m t.val))
        (dependentLayerCost (layerGaussianCost s m)) = triangularOutputEntropy s (O q) := by
    have hbound (t : Fin n) := triangular_receiver_step_bounds r s μ v hv (A q) (b q) (hb q) t
      ((hgeom t).2.2.2.2.2.1 q) (fun i u a => hmom i t u a) (hshift t q)
    have hk (t : Fin n) : conditionalReferenceKL
        (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (unitReferenceJoint (O q)) t)
        (layerGaussianReference s m t.val) ≠ ⊤ := by
      rw [← hT q]
      exact (hbound t).1
    have hm (t : Fin n) (u : Fin m) (a : Fin (s t.val)) :
        Integrable (fun x : LayerBlocks s m n => (x t u a)^2) (O q) := by
      have hh := (hbound t).2 u a
      have hcost : Measurable (fun x : Fin m → Fin (s t.val) → ℝ => (x u a)^2) := by fun_prop
      have hTmom := (dependentLayerPast_integrable_iff (fun a => Fin m → Fin (s a) → ℝ) (T q) t _ hcost).mp hh
      rw [hT q] at hTmom
      unfold unitReferenceJoint at hTmom
      exact (Integrable.of_comp_snd hTmom (by simp))
    simpa [triangularOutputEntropy, hT q] using (layer_canonical_eq_unit_reference s m n (O q) hm hk).symm
  have hh := triangular_layers_variable_ajn r s μ v hv A b hb d c hgeom hAJN hmom hshift
  change (∑ t : Fin n, ∑ i, d t i * conditionalReferenceEntropy (layerPastJoint r (S i) t)
      (layerGaussianReference r m t.val) (layerGaussianCost r m t.val)) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) (d t) c (hgeom t) hAJN) +
      ∑ q, c q * conditionalReferenceEntropy (T q)
        (Measure.pi (fun t : Fin n => layerGaussianReference s m t.val)) (dependentLayerCost (layerGaussianCost s m)) at hh
  simpa only [hin,hout] using hh

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``triangular_layers_canonical_ajn).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "triangular_layers_canonical_ajn depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
