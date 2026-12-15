import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal BigOperators
variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

theorem varianceSmoothedConditionalReferenceKL_standard_ne_top
    (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (hR : ∀ i, Integrable (fun p => (p.2 i)^2) R) :
    conditionalReferenceKL (varianceSmoothedJoint R v) (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤ := by
  let B : ℝ := max 1 (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n)
  let q := vectorGaussianPDF (0 : Fin n → ℝ) 1
  let c : (Fin n → ℝ) → ℝ := fun y => Real.log B + -Real.log (q y)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (le_max_left _ _)
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hqpos (y) : 0 < q y := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hcost0 (y) : 0 ≤ -Real.log (q y) := by
    rw [show -Real.log (q y) = _ from standard_vector_gaussian_log_density y]
    apply Finset.sum_nonneg
    intro i _
    have hp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    positivity
  have hc : Measurable c := measurable_const.add hq.log.neg
  have hci : Integrable (fun p : Γ × (Fin n → ℝ) => c p.2) (varianceSmoothedJoint R v) := by
    unfold c
    apply (integrable_const _).add
    change Integrable (fun p : Γ × (Fin n → ℝ) => -Real.log (vectorGaussianPDF 0 1 p.2)) _
    simp_rw [standard_vector_gaussian_log_density]
    exact integrable_finsetSum _ (fun i _ => (integrable_const _).add
      ((varianceJoint_coordinate_sq_integrable R v i (hR i)).div_const _))
  apply varianceSmoothedConditionalReferenceKL_ne_top_of_bound R v _ c hc hci
  filter_upwards [varianceConditional_coordinate_sq_ae R v hR] with γ hmom
  let μ := varianceSmoothedConditional R v γ
  let g := varianceConditionalRealDensity R v γ
  have hg : Measurable g := (varianceSmoothedDensity_measurable R v γ).ennreal_toReal
  have hg0 (y) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hgB (y) : g y ≤ B := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (varianceSmoothedDensity_le R v γ y)
    have hp : 0 ≤ ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n := by positivity
    rw [ENNReal.toReal_ofReal hp] at h
    exact h.trans (le_max_right _ _)
  have hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    change varianceSmoothedConditional R v γ = _
    rw [varianceSmoothedConditional_eq_withDensity R v hv γ]
    congr 1
    funext y
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (varianceSmoothedDensity_le R v γ y))).symm
  have hν : vectorGaussian (0 : Fin n → ℝ) 1 = volume.withDensity (fun y => ENNReal.ofReal (q y)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hcost : Integrable (fun y => -Real.log (q y)) μ := standard_vector_gaussian_cost_integrable μ hmom
  have hk := bounded_density_reference_kl volume g q hg hq hg0 hqpos B hB hgB μ
    (vectorGaussian (0 : Fin n → ℝ) 1) hμ hν hcost
  refine hk.trans ?_
  have hci' : Integrable c μ := (integrable_const _).add hcost
  have hc0 (y) : 0 ≤ c y := add_nonneg hlogB (hcost0 y)
  rw [← ofReal_integral_eq_lintegral_ofReal hci' (ae_of_all _ hc0)]
  apply ENNReal.ofReal_le_ofReal
  unfold c
  rw [integral_add (integrable_const _) hcost, integral_const]
  simp

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``varianceSmoothedConditionalReferenceKL_standard_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "varianceSmoothedConditionalReferenceKL_standard_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
