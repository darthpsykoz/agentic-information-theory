import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayersComplete
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem triangular_receiver_step_bounds {k m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ t, Measurable (b t)) (t : Fin n) (hA : Function.Surjective (A t))
    (hmom : ∀ i u a, Integrable (fun x => (x t u a)^2) (μ i))
    (hshift : ∀ u a, Integrable (fun γ => (b t γ u a)^2)
      (Measure.pi (fun i => (layerLatentPast r (μ i) v t).fst))) :
    let T := triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) A b
    conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) T t)
      (layerGaussianReference s m t.val) ≠ ⊤ ∧
    ∀ u a, Integrable (fun z => (z.2 u a)^2)
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) T t) := by
  let U := fun i => layerLatentPast r (μ i) v t
  haveI : ∀ i, IsProbabilityMeasure (U i) := fun _ => inferInstance
  let F := fun x => ((),triangularPrefix r s t A b x)
  have hF : Measurable F := by
    have hAm (p : Fin n) : Measurable (A p) := (A p).continuous_of_finiteDimensional.measurable
    unfold F triangularPrefix
    fun_prop
  have hU (i : Fin k) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun z => (z.2 u a)^2) (U i) :=
    layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i u a)
  have he : dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ)
      (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) A b) t =
      receiverBlockJoint (fun i => smoothedBlockJoint (U i) v) (A t) (b t) F := by
    rw [triangularReceiver_past_eq r s _ A b hb t]
    congr 2
    funext i
    change layerPastJoint r (smoothedLayerLaw r (μ i) v) t = smoothedBlockJoint (U i) v
    exact smoothedLayerLaw_past_factor r (μ i) v t
  dsimp only
  rw [he]
  constructor
  · exact receiverSmoothedBlock_conditionalKL_ne_top U v hv (A t) hA (b t) (hb t) F hF hU hshift
  · intro u a
    apply receiverBlock_coordinate_sq U v u (A t) (b t) (hb t) F hF (fun i a => hU i u a) ?_ a
    intro a
    exact receiverCurrentShift_moments U v u (A t) (b t) (hb t) a (hshift u a)

/-- The input weights may vary by layer; receiver weights remain common so
that the actual receiver entropies combine by the dependent chain rule. -/
theorem triangular_layers_variable_ajn {k j m n : ℕ} (r s : ℕ → ℕ)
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
    (∑ t : Fin n, ∑ i, d t i * conditionalReferenceEntropy
      (layerPastJoint r (smoothedLayerLaw r (μ i) v) t)
      (layerGaussianReference r m t.val) (layerGaussianCost r m t.val)) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) (d t) c (hgeom t) hAJN) +
      ∑ q, c q * conditionalReferenceEntropy
        (triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q))
        (Measure.pi (fun t : Fin n => layerGaussianReference s m t.val))
        (dependentLayerCost (layerGaussianCost s m)) := by
  let T := fun q => triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q)
  have hmap (q : Fin j) : Measurable (triangularOutput r s (A q) (b q)) := by
    have hA (t : Fin n) : Measurable (A q t) := (A q t).continuous_of_finiteDimensional.measurable
    have hbq (t : Fin n) : Measurable (b q t) := hb q t
    unfold triangularOutput layerRestriction
    fun_prop
  haveI : ∀ q, IsProbabilityMeasure (T q) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk (hmap q)).aemeasurable).mpr inferInstance
  have hbound (q : Fin j) (t : Fin n) := triangular_receiver_step_bounds r s μ v hv (A q) (b q) (hb q) t
    ((hgeom t).2.2.2.2.2.1 q) (fun i u a => hmom i t u a) (hshift t q)
  have hkl (q : Fin j) (t : Fin n) : conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t)
      (layerGaussianReference s m t.val) ≠ ⊤ := (hbound q t).1
  have hcost (q : Fin j) (t : Fin n) : Integrable (fun z => layerGaussianCost s m t.val (z.2 t)) (T q) := by
    apply (dependentLayerPast_integrable_iff (fun a => Fin m → Fin (s a) → ℝ) (T q) t _
      (layerGaussianCost_measurable s m t.val)).mp
    haveI : IsProbabilityMeasure (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    unfold layerGaussianCost blockReferenceCost
    apply integrable_finsetSum
    intro u hu
    simp_rw [standard_vector_gaussian_log_density]
    exact integrable_finsetSum _ (fun a _ => (integrable_const _).add (((hbound q t).2 u a).div_const _))
  have hchain (q : Fin j) := dependent_layer_chain_of_steps (fun a => Fin m → Fin (s a) → ℝ)
    n (T q) (layerGaussianReference s m) (layerGaussianCost s m)
    (layerGaussianCost_measurable s m) (hcost q) (hkl q)
  have hstep (t : Fin n) := triangular_layer_ajn r s μ v hv A b hb t (d t) c (hgeom t) hAJN
    (fun i u a => hmom i t u a) (hshift t)
  change (∑ t : Fin n, ∑ i, d t i * conditionalReferenceEntropy
      (layerPastJoint r (smoothedLayerLaw r (μ i) v) t)
      (layerGaussianReference r m t.val) (layerGaussianCost r m t.val)) ≤
    (m : ℝ) * (∑ t : Fin n, ajnLayerConstant (fun q => A q t) (d t) c (hgeom t) hAJN) +
      ∑ q, c q * conditionalReferenceEntropy (T q)
        (Measure.pi (fun t : Fin n => layerGaussianReference s m t.val))
        (dependentLayerCost (layerGaussianCost s m))
  simp_rw [hchain, Finset.mul_sum]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib] at hh
  conv at hh =>
    rhs
    arg 2
    rw [Finset.sum_comm]
  exact hh

open Lean in
run_cmd do
  for decl in #[``triangular_receiver_step_bounds, ``triangular_layers_variable_ajn] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
