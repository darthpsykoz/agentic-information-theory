import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalVarianceEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical

/-! Conditional Gaussian smoothing bounds in block and layer coordinates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- Flattening preserves the standard Gaussian additive reference cost. -/
theorem blockFlatten_gaussian_cost (n r : ℕ) (x : Fin n → Fin r → ℝ) :
    -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 ((blockUnflatten n r).symm x)) =
      ∑ t, -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 (x t)) := by
  simp_rw [standard_vector_gaussian_log_density]
  rw [← (finProdFinEquiv (m := n) (n := r)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro i hi
  rw [blockFlatten_apply, Equiv.symm_apply_apply]

/-- Flattened Gaussian smoothing gives a block lower bound with the correct
real dimension n*r, including empty blocks. -/
theorem smoothedBlock_referenceEntropy_lower {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (hR : ∀ t i, Integrable (fun z => (z.2 t i)^2) R) :
    -Real.log (gaussianDensityCeiling (n*r) v) ≤
      conditionalReferenceEntropy (smoothedBlockJoint R v)
        (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
        (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) := by
  let e := blockUnflatten n r
  let Rflat := R.map (Prod.map id e.symm)
  have hmeas : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : IsProbabilityMeasure Rflat := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hm (u : Fin (n*r)) : Integrable (fun z : Γ × (Fin (n*r) → ℝ) => (z.2 u)^2) Rflat := by
    apply (integrable_map_measure (g := fun z : Γ × (Fin (n*r) → ℝ) => (z.2 u)^2)
      (by fun_prop) hmeas.aemeasurable).mpr
    simpa only [Function.comp_def,Prod.map_snd,e,blockFlatten_apply] using
      hR (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have h := varianceSmoothed_referenceEntropy_lower Rflat v hv hm
  have hcost : (fun x : Fin (n*r) → ℝ => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 x)) ∘ e.symm =
      blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)) := by
    funext x
    exact blockFlatten_gaussian_cost n r x
  have hc : Measurable (fun x : Fin (n*r) → ℝ => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 x)) := by
    unfold vectorGaussianPDF; fun_prop
  have he := conditionalReferenceEntropy_output_equiv (varianceSmoothedJoint Rflat v)
    (vectorGaussian (0 : Fin (n*r) → ℝ) 1) _ hc e
  rw [hcost,blockUnflatten_gaussian, ← smoothedBlockJoint_unflatten] at he
  rw [he]
  exact h

open Lean in
run_cmd do
  for decl in #[``blockFlatten_gaussian_cost, ``smoothedBlock_referenceEntropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
