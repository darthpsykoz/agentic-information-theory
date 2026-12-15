import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerSumBox
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerPastBridge

/-! The whole Gaussian-smoothed input entropy decomposes into its actual
conditional layer entropies. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- Exact dependent-layer chain for canonical differential entropy of a
Gaussian-smoothed input, with all KL and integrability conditions derived
from finite input coordinate second moments. -/
theorem smoothed_input_layer_entropy_chain {m n : ℕ} (r : ℕ → ℕ)
    (μ : Measure (LayerBlocks r m n)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v ≠ 0)
    (hmom : ∀ t u a, Integrable (fun x => (x t u a)^2) μ) :
    triangularOutputEntropy r (smoothedLayerLaw r μ v) =
      ∑ t : Fin n, triangularInputLayerEntropy r (smoothedLayerLaw r μ v) t := by
  let S := smoothedLayerLaw r μ v
  let P := unitReferenceJoint S
  haveI : IsProbabilityMeasure S := inferInstance
  haveI : IsProbabilityMeasure P := inferInstance
  let R := fun t => layerLatentPast r μ v t
  let J := fun t => layerPastJoint r S t
  haveI : ∀ t, IsProbabilityMeasure (R t) := fun _ => inferInstance
  haveI : ∀ t, IsProbabilityMeasure (J t) := fun t =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hR (t : Fin n) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun z => (z.2 u a)^2) (R t) :=
    layerLatentPast_coordinate_sq_integrable r μ v t u a (hmom t u a)
  have hJ (t : Fin n) : J t = smoothedBlockJoint (R t) v := smoothedLayerLaw_past_factor r μ v t
  have hJmom (t : Fin n) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun z => (z.2 u a)^2) (J t) := by
    rw [hJ]
    exact smoothedBlock_coordinate_sq (R t) v u a (hR t u a)
  have hJkl (t : Fin n) : conditionalReferenceKL (J t) (layerGaussianReference r m t.val) ≠ ⊤ := by
    rw [hJ]
    exact smoothedBlockJoint_conditionalKL_ne_top (R t) v hv (hR t)
  have hSmom (t : Fin n) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun x : LayerBlocks r m n => (x t u a)^2) S := by
    have hh := hJmom t u a
    unfold J layerPastJoint at hh
    exact (integrable_map_measure (show AEStronglyMeasurable
      (fun z : layerPrefix (m := m) r t × (Fin m → Fin (r t.val) → ℝ) => (z.2 u a)^2) _ from
      (show Measurable (fun z : layerPrefix (m := m) r t × (Fin m → Fin (r t.val) → ℝ) => (z.2 u a)^2) by fun_prop).aestronglyMeasurable)
      (by fun_prop)).mp hh
  have hPast (t : Fin n) : dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) P t =
      (J t).map (Prod.map (fun x => ((),x)) id) := dependentLayerPastJoint_unit_eq r S t
  have hKL (t : Fin n) : conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) P t)
      (layerGaussianReference r m t.val) ≠ ⊤ := by
    rw [hPast]
    exact ne_top_of_le_ne_top (hJkl t) (conditionalReferenceKL_coarsen (J t)
      (layerGaussianReference r m t.val) (fun x => ((),x)) (measurable_const.prodMk measurable_id))
  have hcan := layer_canonical_eq_unit_reference r m n S hSmom hKL
  have hcost (t : Fin n) : Integrable (fun z : Unit × LayerBlocks r m n => layerGaussianCost r m t.val (z.2 t)) P :=
    (layerGaussianCost_integrable r m n S hSmom t).comp_snd (Measure.dirac ())
  have hchain := dependent_layer_chain_of_steps (fun a => Fin m → Fin (r a) → ℝ) n P
    (layerGaussianReference r m) (layerGaussianCost r m) (layerGaussianCost_measurable r m) hcost hKL
  change triangularOutputEntropy r S = _
  rw [show triangularOutputEntropy r S = _ from hcan, hchain]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hPast,conditionalReferenceEntropy_add_unit]
  simpa [triangularInputLayerEntropy,J,S] using layer_conditional_canonical_entropy r m t.val (J t) (hJmom t) (hJkl t)

open Lean in
run_cmd do
  for decl in #[``smoothed_input_layer_entropy_chain] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
