import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayersSum

/-! Fully discharged triangular layer entropy inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem dependentLayerPast_integrable_iff {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] {n : ℕ}
    (P : Measure (Γ × (∀ i : Fin n, E i.val))) (t : Fin n)
    (c : E t.val → ℝ) (hc : Measurable c) :
    Integrable (fun z => c z.2) (dependentLayerPastJoint P t) ↔
      Integrable (fun z => c (z.2 t)) P := by
  unfold dependentLayerPastJoint
  exact integrable_map_measure (hc.comp measurable_snd).aestronglyMeasurable (by fun_prop)

theorem triangular_layers_ajn {k j m n : ℕ} (r s : ℕ → ℕ)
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
 :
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
  have hin (i : Fin k) (t : Fin n) :
      Integrable (fun z => layerGaussianCost r m t.val z.2)
        (layerPastJoint r (smoothedLayerLaw r (μ i) v) t) := by
    rw [smoothedLayerLaw_past_factor]
    unfold layerGaussianCost blockReferenceCost
    exact integrable_finsetSum _ (fun u _ => smoothedBlock_reference_cost
      (layerLatentPast r (μ i) v t) v u (fun a =>
        layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i t u a)))
  have hPi (i : Fin k) (t : Fin n) : Integrable (fun z => layerGaussianCost r m t.val (z.2 t)) (P i) := by
    apply (dependentLayerPast_integrable_iff (fun a => Fin m → Fin (r a) → ℝ) (P i) t _
      (layerGaussianCost_measurable r m t.val)).mp
    rw [show P i = unitReferenceJoint (smoothedLayerLaw r (μ i) v) from rfl, dependentLayerPastJoint_unit_eq]
    apply (integrable_map_measure ((layerGaussianCost_measurable r m t.val).comp measurable_snd).aestronglyMeasurable
      ((measurable_const.prodMk measurable_id).prodMap measurable_id).aemeasurable).mpr
    exact hin i t
  have hPk (i : Fin k) (t : Fin n) : conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) (P i) t)
      (layerGaussianReference r m t.val) ≠ ⊤ := by
    let U := layerLatentPast r (μ i) v t
    let M := layerPastJoint r (smoothedLayerLaw r (μ i) v) t
    haveI : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hK : conditionalReferenceKL M (layerGaussianReference r m t.val) ≠ ⊤ := by
      rw [show M = layerPastJoint r (smoothedLayerLaw r (μ i) v) t from rfl, smoothedLayerLaw_past_factor]
      exact smoothedBlockJoint_conditionalKL_ne_top U v hv (fun u a =>
        layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i t u a))
    rw [show P i = unitReferenceJoint (smoothedLayerLaw r (μ i) v) from rfl, dependentLayerPastJoint_unit_eq]
    exact ne_top_of_le_ne_top hK (conditionalReferenceKL_coarsen M (layerGaussianReference r m t.val)
      (fun x => ((),x)) (measurable_const.prodMk measurable_id))
  let U := fun t i => layerLatentPast r (μ i) v t
  haveI : ∀ t i, IsProbabilityMeasure (U t i) := fun _ _ => inferInstance
  let F := fun t q x => ((),triangularPrefix r s t (A q) (b q) x)
  have hF (t : Fin n) (q : Fin j) : Measurable (F t q) := by
    have hA (p : Fin n) : Measurable (A q p) := (A q p).continuous_of_finiteDimensional.measurable
    have hbq (p : Fin n) : Measurable (b q p) := hb q p
    unfold F triangularPrefix
    fun_prop
  have hU (t : Fin n) (i : Fin k) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun z => (z.2 u a)^2) (U t i) :=
    layerLatentPast_coordinate_sq_integrable r (μ i) v t u a (hmom i t u a)
  have ho (q : Fin j) (t : Fin n) :
      dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t =
      receiverBlockJoint (fun i => smoothedBlockJoint (U t i) v) (A q t) (b q t) (F t q) := by
    rw [show T q = triangularReceiverJoint r s (fun i => smoothedLayerLaw r (μ i) v) (A q) (b q) from rfl,
      triangularReceiver_past_eq r s _ (A q) (b q) (hb q) t]
    congr 2
    funext i
    change layerPastJoint r (smoothedLayerLaw r (μ i) v) t = smoothedBlockJoint (U t i) v
    exact smoothedLayerLaw_past_factor r (μ i) v t
  have hout (q : Fin j) (t : Fin n) : Integrable (fun z => layerGaussianCost s m t.val z.2)
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t) := by
    rw [ho]
    unfold layerGaussianCost blockReferenceCost
    apply integrable_finsetSum
    intro u hu
    apply receiverBlock_reference_cost (U t) v u (A q t) (b q t) (hb q t) (F t q) (hF t q)
      (fun i a => hU t i u a)
    intro a
    exact receiverCurrentShift_moments (U t) v u (A q t) (b q t) (hb q t) a (hshift t q u a)
  have hTi (q : Fin j) (t : Fin n) : Integrable (fun z => layerGaussianCost s m t.val (z.2 t)) (T q) :=
    (dependentLayerPast_integrable_iff (fun a => Fin m → Fin (s a) → ℝ) (T q) t _
      (layerGaussianCost_measurable s m t.val)).mp (hout q t)
  have hTk (q : Fin j) (t : Fin n) : conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (T q) t)
      (layerGaussianReference s m t.val) ≠ ⊤ := by
    rw [ho]
    exact receiverSmoothedBlock_conditionalKL_ne_top (U t) v hv (A q t) (hgeom t |>.2.2.2.2.2.1 q)
      (b q t) (hb q t) (F t q) (hF t q) (hU t) (hshift t q)
  exact triangular_layers_ajn_of_chain_conditions r s μ v hv A b hb d c hgeom hAJN hmom hshift hPi hTi hPk hTk

open Lean in
run_cmd do
  for decl in #[``dependentLayerPast_integrable_iff, ``triangular_layers_ajn] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
