import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VarianceEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

theorem vectorGaussian_entropy_floor {d : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    (d : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)) ≤
      canonicalDensityEntropy volume (vectorGaussian (0 : Fin d → ℝ) v) := by
  let g := vectorGaussianPDF (0 : Fin d → ℝ) v
  have hg : Measurable g := by unfold g vectorGaussianPDF; fun_prop
  have hg0 (x) : 0 ≤ g x := by unfold g vectorGaussianPDF; exact Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hgi : Integrable g volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun i => integrable_gaussianPDFReal ((0 : Fin d → ℝ) i) v)
  have hh := bounded_density_ajn_entropy_lower (vectorGaussian (0 : Fin d → ℝ) v) g hg hg0
    (gaussianDensityCeiling d v) (gaussianDensityCeiling_pos d v hv)
    (fun x => vectorGaussianPDF_variance_le v 0 x) (vectorGaussian_eq_withDensity _ hv) hgi
    (varianceGaussian_coordinate_sq_integrable v)
  change -Real.log (gaussianDensityCeiling d v) ≤ canonicalDensityEntropy volume (vectorGaussian (0 : Fin d → ℝ) v) at hh
  unfold gaussianDensityCeiling at hh
  rw [Real.log_pow] at hh
  convert hh using 1 <;> ring

theorem blockGaussian_entropy_floor {n r : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    (n : ℝ) * ((r : ℝ) * (-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) ≤
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ))))
        (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v)) := by
  have hh := vectorGaussian_entropy_floor (d := n*r) v hv
  have he := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ))
    (vectorGaussian (0 : Fin (n*r) → ℝ) v) (blockUnflatten n r)
  rw [blockUnflatten_volume,blockUnflatten_gaussian] at he
  rw [he]
  convert hh using 1 <;> push_cast <;> ring
open Lean in
run_cmd do
  for decl in #[``vectorGaussian_entropy_floor, ``blockGaussian_entropy_floor] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
