import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputReference

/-! Direct mutual-information bound in grouped layer coordinates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem conditionalSmoothedLayerJoint_snd {Γ : Type*} [MeasurableSpace Γ] {m n : ℕ}
    (r : ℕ → ℕ) (R : Measure (Γ × LayerBlocks r m n)) [IsProbabilityMeasure R] (v : ℝ≥0) :
    (conditionalSmoothedLayerJoint r R v).snd = smoothedLayerLaw r R.snd v := by
  let N := layerNoise (L := n) (n := m) r v
  have he : Measurable (fun z : LayerBlocks r m n × LayerBlocks r m n => fun i => z.1 i + z.2 i) := by fun_prop
  have hf : Measurable (fun z : (Γ × LayerBlocks r m n) × LayerBlocks r m n =>
      (z.1.1,fun i => z.1.2 i + z.2 i)) := by fun_prop
  have hprod := Measure.map_prod_map R N measurable_snd measurable_id
  rw [Measure.map_id] at hprod
  unfold conditionalSmoothedLayerJoint smoothedLayerLaw Measure.snd
  rw [Measure.map_map measurable_snd hf, hprod,
    Measure.map_map he (measurable_snd.prodMap measurable_id)]
  rfl

/-- For arbitrary message/input dependence, independent Gaussian smoothing
bounds the mutual information by the sum of the true conditional layer
entropies plus a variance-dependent constant. -/
theorem conditionalSmoothedLayer_information_le {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {m n : ℕ} (r : ℕ → ℕ) (R : Measure (Γ × LayerBlocks r m n)) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ t u a, Integrable (fun z => (z.2 t u a)^2) R) :
    let P := conditionalSmoothedLayerJoint r R v
    jointMutualInformation P ≠ ⊤ ∧
    (jointMutualInformation P).toReal ≤
      (∑ t : Fin n, triangularInputLayerEntropy r (smoothedLayerLaw r R.snd v) t) +
        (m : ℝ)*(∑ t : Fin n, layerEntropyLowerConstant (r t.val) v) := by
  let P := conditionalSmoothedLayerJoint r R v
  let Q := Measure.pi (fun t : Fin n => layerGaussianReference r m t.val)
  let c : LayerBlocks r m n → ℝ := dependentLayerCost (layerGaussianCost r m)
  haveI : IsProbabilityMeasure P := inferInstance
  haveI : IsProbabilityMeasure Q := inferInstance
  have h := conditionalSmoothedLayer_entropy_lower r R v hv hR
  have hfin : conditionalReferenceKL P Q ≠ ⊤ := h.1
  have hMI : jointMutualInformation P ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (jointMutualInformation_le_klDiv_prod P Q)
  have hμmom (t : Fin n) (u : Fin m) (a : Fin (r t.val)) :
      Integrable (fun x : LayerBlocks r m n => (x t u a)^2) R.snd := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : LayerBlocks r m n => (x t u a)^2) _ from
      (show Measurable (fun x : LayerBlocks r m n => (x t u a)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr
    exact hR t u a
  have hdiff := mutualInformation_eq_reference_entropy_difference P Q c hfin
  have href : referenceMeasureEntropy P.snd Q c =
      ∑ t : Fin n, triangularInputLayerEntropy r (smoothedLayerLaw r R.snd v) t := by
    rw [conditionalSmoothedLayerJoint_snd]
    exact smoothed_input_reference_eq_layer_sum r R.snd v hv hμmom
  change jointMutualInformation P ≠ ⊤ ∧ _
  refine ⟨hMI,?_⟩
  change (jointMutualInformation P).toReal = referenceMeasureEntropy P.snd Q c -
    conditionalReferenceEntropy P Q c at hdiff
  rw [href] at hdiff
  linarith [h.2]

open Lean in
run_cmd do
  for decl in #[``conditionalSmoothedLayerJoint_snd, ``conditionalSmoothedLayer_information_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
