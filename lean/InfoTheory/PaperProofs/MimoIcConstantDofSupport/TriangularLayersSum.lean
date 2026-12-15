import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerAjn
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerPastBridge
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

def layerGaussianReference (r : ℕ → ℕ) (m a : ℕ) : Measure (Fin m → Fin (r a) → ℝ) :=
  Measure.pi (fun _ : Fin m => vectorGaussian (0 : Fin (r a) → ℝ) 1)

def layerGaussianCost (r : ℕ → ℕ) (m a : ℕ) (x : Fin m → Fin (r a) → ℝ) : ℝ :=
  blockReferenceCost (fun y => -Real.log (vectorGaussianPDF (0 : Fin (r a) → ℝ) 1 y)) x

instance layerGaussianReference_probability (r : ℕ → ℕ) (m a : ℕ) :
    IsProbabilityMeasure (layerGaussianReference r m a) := by unfold layerGaussianReference; infer_instance

theorem layerGaussianCost_measurable (r : ℕ → ℕ) (m a : ℕ) : Measurable (layerGaussianCost r m a) := by
  unfold layerGaussianCost blockReferenceCost
  apply Finset.measurable_sum
  intro i hi
  unfold vectorGaussianPDF
  fun_prop

/-- Sum actual triangular layer inequalities via the dependent chain. -/
theorem triangular_layers_ajn_of_chain_conditions {k j m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : Fin j → ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ q : Fin j, ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ q t, Measurable (b q t))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : ∀ t, AjnLayerGeometry (fun q => A q t) d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (hmom : ∀ i t u a, Integrable (fun x => (x t u a)^2) (μ i))
    (hshift : ∀ t q u a, Integrable (fun γ => (b q t γ u a)^2)
      (Measure.pi (fun i => (layerLatentPast r (μ i) v t).fst)))
    (hPi : ∀ i t, Integrable (fun z => layerGaussianCost r m t.val (z.2 t))
      (unitReferenceJoint (smoothedLayerLaw r (μ i) v)))
    (hTi : ∀ q t, Integrable (fun z => layerGaussianCost s m t.val (z.2 t))
      (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)))
    (hPk : ∀ i t, conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ)
        (unitReferenceJoint (smoothedLayerLaw r (μ i) v)) t) (layerGaussianReference r m t.val) ≠ ⊤)
    (hTk : ∀ q t, conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ)
        (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)) t)
      (layerGaussianReference s m t.val) ≠ ⊤) :
    (∑ i, d i * conditionalReferenceEntropy (unitReferenceJoint (smoothedLayerLaw r (μ i) v))
      (Measure.pi (fun t : Fin n => layerGaussianReference r m t.val)) (dependentLayerCost (layerGaussianCost r m))) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) d c (hgeom t) hAJN) +
      ∑ q, c q * conditionalReferenceEntropy
        (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q))
        (Measure.pi (fun t : Fin n => layerGaussianReference s m t.val)) (dependentLayerCost (layerGaussianCost s m)) := by
  let P := fun i => unitReferenceJoint (smoothedLayerLaw r (μ i) v)
  let T := fun q => triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)
  haveI : ∀ i, IsProbabilityMeasure (P i) := fun _ => inferInstance
  have hmap (q : Fin j) : Measurable (triangularOutput r s (A q) (b q)) := by
    have hA (t : Fin n) : Measurable (A q t) := (A q t).continuous_of_finiteDimensional.measurable
    have hbq (t : Fin n) : Measurable (b q t) := hb q t
    unfold triangularOutput layerRestriction
    fun_prop
  haveI : ∀ q, IsProbabilityMeasure (T q) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk (hmap q)).aemeasurable).mpr inferInstance
  have hp (i : Fin k) (t : Fin n) :
      conditionalReferenceEntropy (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) (P i) t)
        (layerGaussianReference r m t.val) (layerGaussianCost r m t.val) =
      conditionalReferenceEntropy (layerPastJoint r (smoothedLayerLaw r (μ i) v) t)
        (layerGaussianReference r m t.val) (layerGaussianCost r m t.val) := by
    let M := layerPastJoint r (smoothedLayerLaw r (μ i) v) t
    haveI : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    rw [show P i = unitReferenceJoint (smoothedLayerLaw r (μ i) v) from rfl,
      dependentLayerPastJoint_unit_eq, conditionalReferenceEntropy_add_unit]
  have hstep (t : Fin n) :
      (∑ i, d i * conditionalReferenceEntropy
        (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) (P i) t)
        (layerGaussianReference r m t.val) (layerGaussianCost r m t.val)) ≤
      (m : ℝ) * ajnLayerConstant (fun q => A q t) d c (hgeom t) hAJN +
      ∑ q, c q * conditionalReferenceEntropy
        (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t)
        (layerGaussianReference s m t.val) (layerGaussianCost s m t.val) := by
    simp_rw [hp]
    exact triangular_layer_ajn r s μ v hv A b hb t d c (hgeom t) hAJN (fun i u a => hmom i t u a) (hshift t)
  have hpi (i : Fin k) := dependent_layer_chain_of_steps (fun a => Fin m → Fin (r a) → ℝ)
    n (P i) (layerGaussianReference r m) (layerGaussianCost r m)
    (layerGaussianCost_measurable r m) (hPi i) (hPk i)
  have hti (q : Fin j) := dependent_layer_chain_of_steps (fun a => Fin m → Fin (s a) → ℝ)
    n (T q) (layerGaussianReference s m) (layerGaussianCost s m)
    (layerGaussianCost_measurable s m) (hTi q) (hTk q)
  change (∑ i, d i * conditionalReferenceEntropy (P i) _ _) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) d c (hgeom t) hAJN) +
      ∑ q, c q * conditionalReferenceEntropy (T q) _ _
  simp_rw [hpi,hti,Finset.mul_sum]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib] at hh
  conv at hh =>
    lhs
    rw [Finset.sum_comm]
  conv at hh =>
    rhs
    arg 2
    rw [Finset.sum_comm]
  exact hh

open Lean in
run_cmd do
  for decl in #[``layerGaussianCost_measurable, ``triangular_layers_ajn_of_chain_conditions] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
