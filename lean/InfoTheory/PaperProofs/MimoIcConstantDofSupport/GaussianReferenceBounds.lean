import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEntropyFloor

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- Every nondegenerate centered Gaussian has finite KL against the standard
Gaussian, including the empty-coordinate Gaussian. -/
theorem vectorGaussian_standard_kl_ne_top {d : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    klDiv (vectorGaussian (0 : Fin d → ℝ) v) (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤ := by
  let g := vectorGaussianPDF (0 : Fin d → ℝ) v
  have hg : Measurable g := by unfold g vectorGaussianPDF; fun_prop
  have hg0 (x) : 0 ≤ g x := by unfold g vectorGaussianPDF; exact Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  exact (bounded_density_gaussian_entropy g hg hg0 (gaussianDensityCeiling d v)
    (gaussianDensityCeiling_pos d v hv) (fun x => vectorGaussianPDF_variance_le v 0 x)
    (vectorGaussian (0 : Fin d → ℝ) v) (vectorGaussian_eq_withDensity _ hv)
    (varianceGaussian_coordinate_sq_integrable v)).1

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``vectorGaussian_standard_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "vectorGaussian_standard_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
