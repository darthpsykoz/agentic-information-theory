import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VarianceEntropyLower

/-! Integrated lower entropy bound for conditional Gaussian smoothing. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem varianceSmoothed_referenceEntropy_lower {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (hR : ∀ i, Integrable (fun z => (z.2 i)^2) R) :
    -Real.log (gaussianDensityCeiling d v) ≤
      conditionalReferenceEntropy (varianceSmoothedJoint R v) (vectorGaussian (0 : Fin d → ℝ) 1)
        (fun x => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 x)) := by
  let P := varianceSmoothedJoint R v
  let Q := vectorGaussian (0 : Fin d → ℝ) 1
  let q := vectorGaussianPDF (0 : Fin d → ℝ) 1
  let c := fun x => -Real.log (q x)
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hc : Measurable c := hq.log.neg
  have hq0 (x) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hfinite : conditionalReferenceKL P Q ≠ ⊤ :=
    varianceSmoothedConditionalReferenceKL_standard_ne_top R v hv hR
  have hci : Integrable c P.snd := by
    apply standard_vector_gaussian_cost_integrable
    intro i
    exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin d → ℝ => (x i)^2) _ from
      (show Measurable (fun x : Fin d → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr (varianceJoint_coordinate_sq_integrable R v i (hR i))
  have hfst : P.fst = R.fst := by rw [show P = varianceSmoothedJoint R v from rfl,
    varianceSmoothedJoint_eq_compProd, Measure.fst_compProd]
  have hi := conditionalReferenceEntropy_kernel_integrable P Q c hc hci hfinite
  have he := conditionalReferenceEntropy_ae_ajn P Q q hq hq0 hQ hci hfinite
  have hm := varianceConditional_coordinate_sq_ae R v hR
  have hk := varianceSmoothedJoint_condKernel R v
  have hl : ∀ᵐ γ ∂P.fst, -Real.log (gaussianDensityCeiling d v) ≤
      referenceMeasureEntropy (P.condKernel γ) Q c := by
    rw [hfst] at he ⊢
    filter_upwards [he,hm,hk] with γ hγ hmγ hkγ
    rw [hγ,hkγ]
    exact varianceConditional_entropy_lower R v hv γ hmγ
  have hmle := integral_mono_ae (integrable_const _) hi hl
  rw [integral_const] at hmle
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hmle
  rw [conditionalReferenceEntropy_eq_kernel_integral P Q c hc hci hfinite]
  exact hmle

open Lean in
run_cmd do
  for decl in #[``varianceSmoothed_referenceEntropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
