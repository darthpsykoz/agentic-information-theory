import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedLayerPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputLayerChain

/-! Lower conditional entropy for a whole Gaussian-smoothed layer tuple. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem conditionalLayerLatentPast_coordinate_sq {Γ : Type*} [MeasurableSpace Γ] {m n : ℕ}
    (r : ℕ → ℕ) (R : Measure (Γ × LayerBlocks r m n)) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin n) (u : Fin m) (a : Fin (r t.val))
    (hR : Integrable (fun z => (z.2 t u a)^2) R) :
    Integrable (fun z => (z.2 u a)^2) (conditionalLayerLatentPast r R v t) := by
  unfold conditionalLayerLatentPast
  apply (integrable_map_measure (g := fun z : (Γ × layerPrefix (m := m) r t) ×
    (Fin m → Fin (r t.val) → ℝ) => (z.2 u a)^2) (by fun_prop) (by fun_prop)).mpr
  exact hR.comp_fst _

/-- The reference conditional entropy of the entire smoothed input tuple is
bounded below by a constant linear in block length. -/
theorem conditionalSmoothedLayer_entropy_lower {Γ : Type*} [MeasurableSpace Γ] {m n : ℕ}
    (r : ℕ → ℕ) (R : Measure (Γ × LayerBlocks r m n)) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ t u a, Integrable (fun z => (z.2 t u a)^2) R) :
    let P := conditionalSmoothedLayerJoint r R v
    conditionalReferenceKL P (Measure.pi (fun t : Fin n => layerGaussianReference r m t.val)) ≠ ⊤ ∧
    -(m : ℝ)*(∑ t : Fin n, layerEntropyLowerConstant (r t.val) v) ≤
      conditionalReferenceEntropy P (Measure.pi (fun t : Fin n => layerGaussianReference r m t.val))
        (dependentLayerCost (layerGaussianCost r m)) := by
  let P := conditionalSmoothedLayerJoint r R v
  haveI : IsProbabilityMeasure P := inferInstance
  let U := fun t => conditionalLayerLatentPast r R v t
  haveI : ∀ t, IsProbabilityMeasure (U t) := fun _ => inferInstance
  have hU (t : Fin n) (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 u a)^2) (U t) :=
    conditionalLayerLatentPast_coordinate_sq r R v t u a (hR t u a)
  have hpast (t : Fin n) : dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) P t =
      smoothedBlockJoint (U t) v := conditionalSmoothedLayerJoint_past_factor r R v t
  have hkl (t : Fin n) : conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) P t)
      (layerGaussianReference r m t.val) ≠ ⊤ := by
    rw [hpast]
    exact smoothedBlockJoint_conditionalKL_ne_top (U t) v hv (hU t)
  have hmom (t : Fin n) (u : Fin m) (a : Fin (r t.val)) : Integrable (fun z => (z.2 t u a)^2) P := by
    apply (dependentLayerPast_integrable_iff (fun a => Fin m → Fin (r a) → ℝ) P t
      (fun x => (x u a)^2) (by fun_prop)).mp
    rw [hpast]
    exact smoothedBlock_coordinate_sq (U t) v u a (hU t u a)
  have hcost (t : Fin n) : Integrable (fun z : Γ × LayerBlocks r m n =>
      layerGaussianCost r m t.val (z.2 t)) P := by
    unfold layerGaussianCost blockReferenceCost
    simp_rw [standard_vector_gaussian_log_density]
    exact integrable_finsetSum _ (fun u _ => integrable_finsetSum _ (fun a _ =>
      (integrable_const _).add ((hmom t u a).div_const _)))
  have hstep (t : Fin n) : -(m : ℝ)*layerEntropyLowerConstant (r t.val) v ≤
      conditionalReferenceEntropy (dependentLayerPastJoint (E := fun a => Fin m → Fin (r a) → ℝ) P t)
        (layerGaussianReference r m t.val) (layerGaussianCost r m t.val) := by
    rw [hpast]
    have hh := smoothedBlock_referenceEntropy_lower (U t) v hv (hU t)
    change -Real.log (gaussianDensityCeiling (m*r t.val) v) ≤
      conditionalReferenceEntropy (smoothedBlockJoint (U t) v) (layerGaussianReference r m t.val)
        (layerGaussianCost r m t.val) at hh
    have habs := mul_le_mul_of_nonneg_left (le_abs_self (Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)))
      (show 0 ≤ (m : ℝ)*(r t.val : ℝ) by positivity)
    unfold gaussianDensityCeiling at hh
    rw [Real.log_pow] at hh
    push_cast at hh
    unfold layerEntropyLowerConstant
    nlinarith
  constructor
  · exact dependent_layer_kl_finite_of_steps (fun a => Fin m → Fin (r a) → ℝ) n P
      (layerGaussianReference r m) hkl
  · rw [dependent_layer_chain_of_steps (fun a => Fin m → Fin (r a) → ℝ) n P
      (layerGaussianReference r m) (layerGaussianCost r m) (layerGaussianCost_measurable r m) hcost hkl]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hstep t)
    rw [← Finset.mul_sum] at hh
    exact hh

open Lean in
run_cmd do
  for decl in #[``conditionalLayerLatentPast_coordinate_sq, ``conditionalSmoothedLayer_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
