import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearMoment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- An invertible linear image of a standard Gaussian is dominated by a finite
multiple of Lebesgue measure, giving an essentially bounded density. -/
theorem gaussian_linear_invertible_le_volume {m : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : LinearMap.det L ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (vectorGaussian (0 : Fin m → ℝ) 1).map L ≤ C • volume := by
  let B : ℝ≥0∞ := ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^m)
  let D : ℝ≥0∞ := ENNReal.ofReal |LinearMap.det L|⁻¹
  have hdom : vectorGaussian (0 : Fin m → ℝ) 1 ≤ B • volume := by
    rw [vectorGaussian_eq_withDensity _ (by norm_num)]
    have h : volume.withDensity (fun _ : Fin m → ℝ => B) = B • volume := by
      rw [show (fun _ : Fin m → ℝ => B) = B • (1 : (Fin m → ℝ) → ℝ≥0∞) by ext; simp]
      exact (withDensity_smul B (f := fun _ : Fin m → ℝ => (1 : ℝ≥0∞)) measurable_const).trans (by
        change B • volume.withDensity 1 = B • volume
        rw [withDensity_one])
    rw [← h]
    apply withDensity_mono
    filter_upwards [] with x
    simpa [B] using ENNReal.ofReal_le_ofReal (vectorGaussianPDF_standard_le (0 : Fin m → ℝ) x)
  refine ⟨B*D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hmeas : Measurable L := L.continuous_on_pi.measurable
  have hmap := Measure.map_mono hdom hmeas
  rw [Measure.map_smul _ hmeas.aemeasurable, Real.map_linearMap_volume_pi_eq_smul_volume_pi hL,
    smul_smul] at hmap
  simpa [D, abs_inv] using hmap

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_linear_invertible_le_volume).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_linear_invertible_le_volume depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
