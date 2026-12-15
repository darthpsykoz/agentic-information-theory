import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnConditionalBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVarianceMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKLFinite

/-! Lower entropy bounds for Gaussian-smoothed conditional laws. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- A probability density bounded by B has differential entropy at least
-log B when its Gaussian reference entropy is finite. -/
theorem bounded_density_ajn_entropy_lower {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (B : ℝ) (hB : 0 < B) (hgb : ∀ x, g x ≤ B)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hgi : Integrable g volume) (hmom : ∀ i, Integrable (fun x => (x i)^2) μ) :
    -Real.log B ≤ ajnDifferentialEntropy μ := by
  have hlog := (bounded_density_gaussian_entropy g hg hg0 B hB hgb μ hμ hmom).2.1
  have hnorm : (∫ x, g x ∂volume) = 1 := by
    have hh := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure (Fin d → ℝ)))
      (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))
    rw [← hμ] at hh
    simpa [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul] using hh.symm
  have hle (x) : g x * Real.log (g x) ≤ g x * Real.log B := by
    by_cases hz : g x = 0
    · simp [hz]
    · have hp : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm hz)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (hgb x)) (hg0 x)
  have hh := integral_mono hlog (hgi.mul_const (Real.log B)) hle
  rw [integral_mul_const,hnorm,one_mul] at hh
  have he := ajnDensity_eq_of_density μ g hg hg0 hμ
  have hEq : (∫ x, ajnDensity μ x * Real.log (ajnDensity μ x) ∂volume) =
      ∫ x, g x * Real.log (g x) ∂volume := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [ajnDifferentialEntropy,hEq]
  linarith

open Lean in
run_cmd do
  for decl in #[``bounded_density_ajn_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
