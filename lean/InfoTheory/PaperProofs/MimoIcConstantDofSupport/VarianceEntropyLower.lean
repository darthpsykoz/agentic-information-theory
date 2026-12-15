import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedEntropyLower

/-! Uniform lower entropy bound for conditional Gaussian smoothing. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- The upper bound on a d-dimensional variance-v Gaussian density. -/
def gaussianDensityCeiling (d : ℕ) (v : ℝ≥0) : ℝ :=
  ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^d

theorem gaussianDensityCeiling_pos (d : ℕ) (v : ℝ≥0) (hv : v ≠ 0) :
    0 < gaussianDensityCeiling d v := by
  unfold gaussianDensityCeiling
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  positivity

/-- For every conditional Gaussian mixture, its density has a uniform
ceiling, independent of the conditioning variable and input distribution. -/
theorem varianceConditional_entropy_lower {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (γ : Γ) (hmom : ∀ i, Integrable (fun x => (x i)^2) (varianceSmoothedConditional R v γ)) :
    -Real.log (gaussianDensityCeiling d v) ≤ ajnDifferentialEntropy (varianceSmoothedConditional R v γ) := by
  let g := varianceConditionalRealDensity R v γ
  have hg : Measurable g := (varianceSmoothedDensity_measurable R v γ).ennreal_toReal
  have hg0 (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have hgb (x) : g x ≤ gaussianDensityCeiling d v := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (varianceSmoothedDensity_le R v γ x)
    change g x ≤ (ENNReal.ofReal (gaussianDensityCeiling d v)).toReal at hh
    rwa [ENNReal.toReal_ofReal (gaussianDensityCeiling_pos d v hv).le] at hh
  have hμ : varianceSmoothedConditional R v γ = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    rw [varianceSmoothedConditional_eq_withDensity R v hv γ]
    apply withDensity_congr_ae
    filter_upwards [] with x
    apply (ENNReal.ofReal_toReal ?_).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (varianceSmoothedDensity_le R v γ x)
  exact bounded_density_ajn_entropy_lower _ g hg hg0 _ (gaussianDensityCeiling_pos d v hv)
    hgb hμ (varianceConditional_ajn_integrable R v hv γ).1 hmom

open Lean in
run_cmd do
  for decl in #[``gaussianDensityCeiling_pos, ``varianceConditional_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
