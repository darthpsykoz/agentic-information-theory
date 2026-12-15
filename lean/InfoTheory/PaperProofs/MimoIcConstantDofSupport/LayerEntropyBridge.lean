import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalCanonicalEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayersSum

/-! Canonical receiver tuple entropy and actual conditional layer entropies. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

/-- The layer cost used in the triangular result is the negative log of the
standard Gaussian block density. -/
theorem layerGaussianCost_eq_log_density (width : ℕ → ℕ) (time a : ℕ)
    (x : Fin time → Fin (width a) → ℝ) :
    layerGaussianCost width time a x = -Real.log (layerGaussianDensity width time a x) := by
  unfold layerGaussianCost blockReferenceCost layerGaussianDensity
  have hp (t : Fin time) : vectorGaussianPDF (0 : Fin (width a) → ℝ) 1 (x t) ≠ 0 := by
    unfold vectorGaussianPDF
    exact (Finset.prod_pos (fun j _ => gaussianPDFReal_pos _ _ _ (by norm_num))).ne'
  rw [Real.log_prod (fun t _ => hp t), ← Finset.sum_neg_distrib]

/-- Moment assumptions make each standard Gaussian layer cost integrable. -/
theorem layerGaussianCost_integrable (width : ℕ → ℕ) (time L : ℕ)
    (μ : Measure (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ)) [IsProbabilityMeasure μ]
    (hmom : ∀ a : Fin L, ∀ t : Fin time, ∀ j : Fin (width a.val),
      Integrable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x a t j)^2) μ)
    (a : Fin L) : Integrable (fun x => layerGaussianCost width time a.val (x a)) μ := by
  unfold layerGaussianCost blockReferenceCost
  simp_rw [standard_vector_gaussian_log_density]
  exact integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun j _ =>
    (integrable_const _).add ((hmom a t j).div_const _)))

/-- The triangular receiver's unit-conditioned reference entropy is the
canonical joint differential entropy of its layer tuple. -/
theorem layer_canonical_eq_unit_reference (width : ℕ → ℕ) (time L : ℕ)
    (μ : Measure (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ)) [IsProbabilityMeasure μ]
    (hmom : ∀ a : Fin L, ∀ t : Fin time, ∀ j : Fin (width a.val),
      Integrable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x a t j)^2) μ)
    (hsteps : ∀ a : Fin L, conditionalReferenceKL
      (dependentLayerPastJoint (E := fun a => Fin time → Fin (width a) → ℝ) (unitReferenceJoint μ) a)
      (layerGaussianReference width time a.val) ≠ ⊤) :
    let η := Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      (volume : Measure (Fin (width a.val) → ℝ))))
    canonicalDensityEntropy η μ =
      conditionalReferenceEntropy (unitReferenceJoint μ)
        (Measure.pi (fun a : Fin L => layerGaussianReference width time a.val))
        (dependentLayerCost (layerGaussianCost width time)) := by
  dsimp only
  have hcan := canonical_gaussian_layer_entropy_of_steps width time L μ hmom hsteps
  have hi (a : Fin L) : Integrable (fun z : Unit × (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) =>
      layerGaussianCost width time a.val (z.2 a)) (unitReferenceJoint μ) :=
    (layerGaussianCost_integrable width time L μ hmom a).comp_snd (Measure.dirac ())
  have hc := dependent_layer_chain_of_steps (fun a => Fin time → Fin (width a) → ℝ)
    L (unitReferenceJoint μ) (layerGaussianReference width time) (layerGaussianCost width time)
    (layerGaussianCost_measurable width time) hi hsteps
  rw [hcan.2.2, hc]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  funext x
  exact (layerGaussianCost_eq_log_density width time a.val x).symm

/-- A layer's reference entropy is its conditional differential entropy,
with the latter defined by its conditional RN densities. -/
theorem layer_conditional_canonical_entropy {Γ : Type*} [MeasurableSpace Γ]
    (width : ℕ → ℕ) (time a : ℕ)
    (P : Measure (Γ × (Fin time → Fin (width a) → ℝ))) [IsProbabilityMeasure P]
    (hmom : ∀ t : Fin time, ∀ j : Fin (width a), Integrable (fun z => (z.2 t j)^2) P)
    (hfinite : conditionalReferenceKL P (layerGaussianReference width time a) ≠ ⊤) :
    conditionalReferenceEntropy P (layerGaussianReference width time a) (layerGaussianCost width time a) =
      ∫ γ, canonicalDensityEntropy (Measure.pi (fun _ : Fin time =>
        (volume : Measure (Fin (width a) → ℝ)))) (P.condKernel γ) ∂P.fst := by
  let q := layerGaussianDensity width time a
  let η := Measure.pi (fun _ : Fin time => (volume : Measure (Fin (width a) → ℝ)))
  have hq : Measurable q := by unfold q layerGaussianDensity vectorGaussianPDF; fun_prop
  have hq0 (x : Fin time → Fin (width a) → ℝ) : 0 < q x := by
    unfold q layerGaussianDensity vectorGaussianPDF
    exact Finset.prod_pos (fun t _ => Finset.prod_pos (fun j _ => gaussianPDFReal_pos _ _ _ (by norm_num)))
  have hQ : layerGaussianReference width time a = η.withDensity (fun x => ENNReal.ofReal (q x)) := by
    unfold layerGaussianReference η q layerGaussianDensity
    have hv : (fun _ : Fin time => vectorGaussian (0 : Fin (width a) → ℝ) 1) =
        (fun _ : Fin time => (volume : Measure (Fin (width a) → ℝ)).withDensity
          (fun x => ENNReal.ofReal (vectorGaussianPDF (0 : Fin (width a) → ℝ) 1 x))) := by
      funext t
      exact vectorGaussian_eq_withDensity _ (by norm_num)
    rw [hv]
    exact dependent_pi_withDensity _ _ _
      (fun t x => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _))
      (fun t => by unfold vectorGaussianPDF; rw [volume_pi]; exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal _ _))
  have hp : Integrable (fun z : Γ × (Fin time → Fin (width a) → ℝ) =>
      layerGaussianCost width time a z.2) P := by
    unfold layerGaussianCost blockReferenceCost
    simp_rw [standard_vector_gaussian_log_density]
    exact integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun j _ =>
      (integrable_const _).add ((hmom t j).div_const _)))
  have hc : Integrable (fun x => -Real.log (q x)) P.snd := by
    have hqc : Measurable (fun x => -Real.log (q x)) := by fun_prop
    apply (integrable_map_measure hqc.aestronglyMeasurable measurable_snd.aemeasurable).2
    simpa [Function.comp_def, q, ← layerGaussianCost_eq_log_density] using hp
  have h := conditionalReferenceEntropy_eq_canonical_integral P η (layerGaussianReference width time a)
    q hq hq0 hQ hc hfinite
  simpa only [q, ← layerGaussianCost_eq_log_density] using h

open Lean in
run_cmd do
  for decl in #[``layerGaussianCost_eq_log_density, ``layerGaussianCost_integrable, ``layer_canonical_eq_unit_reference, ``layer_conditional_canonical_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
