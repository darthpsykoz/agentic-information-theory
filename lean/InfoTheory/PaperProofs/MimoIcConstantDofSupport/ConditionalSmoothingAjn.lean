import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- The real-valued Gaussian-mixture density. -/
def smoothedConditionalRealDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) (y : Fin n → ℝ) : ℝ := (smoothedConditionalDensity R γ y).toReal

/-- The conditional density is integrable and satisfies AJN's finite
`∫ g log(1+g)` condition for every conditioning value. -/
theorem smoothedConditional_ajn_integrable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) :
    Integrable (smoothedConditionalRealDensity R γ) volume ∧
      Integrable (fun y => smoothedConditionalRealDensity R γ y *
        Real.log (1 + smoothedConditionalRealDensity R γ y)) volume := by
  let f := smoothedConditionalDensity R γ
  let g := smoothedConditionalRealDensity R γ
  let b : ℝ≥0∞ := ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^n)
  have hf : Measurable f := smoothedConditionalDensity_measurable R γ
  have hbound (y) : f y ≤ b := smoothedConditionalDensity_le R γ y
  have hfin : ∫⁻ y, f y ∂volume = 1 := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ Set.univ)
      (smoothedConditional_eq_withDensity R γ)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hi : Integrable g volume := by
    unfold g smoothedConditionalRealDensity
    exact integrable_toReal_of_lintegral_ne_top hf.aemeasurable (by rw [hfin]; exact ENNReal.one_ne_top)
  have hgle (y) : g y ≤ b.toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound y)
  have hg0 (y) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hlog0 (y) : 0 ≤ Real.log (1+g y) := Real.log_nonneg (by linarith [hg0 y])
  have hlogle (y) : Real.log (1+g y) ≤ Real.log (1+b.toReal) :=
    Real.log_le_log (by linarith [hg0 y]) (by linarith [hgle y])
  refine ⟨hi, ?_⟩
  apply (hi.mul_const (Real.log (1+b.toReal))).mono'
  · have hg : Measurable g := hf.ennreal_toReal
    exact (hg.mul ((measurable_const.add hg).log)).aestronglyMeasurable
  · filter_upwards [] with y
    change |g y * Real.log (1+g y)| ≤ g y * Real.log (1+b.toReal)
    rw [abs_of_nonneg (mul_nonneg (hg0 y) (hlog0 y))]
    exact mul_le_mul_of_nonneg_left (hlogle y) (hg0 y)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``smoothedConditional_ajn_integrable).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "smoothedConditional_ajn_integrable depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
