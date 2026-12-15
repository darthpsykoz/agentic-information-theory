import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVariance

/-! Bounded densities for Gaussian-smoothed marginal laws. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory

/-- Lebesgue density of the output marginal of an arbitrary smoothed joint law. -/
def varianceSmoothedMarginalDensity {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) (v : ℝ≥0) (y : Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (vectorGaussianPDF z.2 v y) ∂R

theorem varianceSmoothedMarginalDensity_measurable {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) : Measurable (varianceSmoothedMarginalDensity R v) := by
  unfold varianceSmoothedMarginalDensity
  apply Measurable.lintegral_prod_right' (ν := R)
    (f := fun p : (Fin d → ℝ) × (Γ × (Fin d → ℝ)) => ENNReal.ofReal (vectorGaussianPDF p.2.2 v p.1))
  unfold vectorGaussianPDF
  fun_prop

/-- The actual smoothed marginal is the measure with that density. -/
theorem varianceSmoothedMarginal_eq_withDensity {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0) :
    (varianceSmoothedJoint R v).snd = volume.withDensity (varianceSmoothedMarginalDensity R v) := by
  let G := vectorGaussian (0 : Fin d → ℝ) v
  have hshift (x : Fin d → ℝ) : G.map (fun z => x+z) = vectorGaussian x v := by
    have h := gaussianShiftKernel_apply v x
    unfold gaussianShiftKernel at h
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h
  ext A hA
  unfold Measure.snd varianceSmoothedJoint
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_apply (by fun_prop) hA]
  change (R.prod G) ((fun z : (Γ × (Fin d → ℝ)) × (Fin d → ℝ) => z.1.2+z.2) ⁻¹' A) = _
  rw [Measure.prod_apply ((show Measurable (fun z : (Γ × (Fin d → ℝ)) × (Fin d → ℝ) => z.1.2+z.2) from by fun_prop) hA),
    withDensity_apply _ hA]
  have he (z : Γ × (Fin d → ℝ)) :
      G ((fun w => z.2+w) ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (vectorGaussianPDF z.2 v y) := by
    rw [← Measure.map_apply (by fun_prop) hA, hshift, vectorGaussian_eq_withDensity _ hv, withDensity_apply _ hA]
  change (∫⁻ z, G ((fun w => z.2+w) ⁻¹' A) ∂R) = _
  simp_rw [he, ← lintegral_indicator hA]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    by_cases hy : y ∈ A <;> simp [hy, varianceSmoothedMarginalDensity]
  · have hm : Measurable (fun p : (Γ × (Fin d → ℝ)) × (Fin d → ℝ) =>
        A.indicator (fun y => ENNReal.ofReal (vectorGaussianPDF p.1.2 v y)) p.2) := by
      apply Measurable.indicator _ (measurable_snd hA)
      unfold vectorGaussianPDF
      fun_prop
    exact hm.aemeasurable

/-- The density bound is uniform in the input distribution. -/
theorem varianceSmoothedMarginalDensity_le {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (y : Fin d → ℝ) :
    varianceSmoothedMarginalDensity R v y ≤ ENNReal.ofReal (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^d) := by
  unfold varianceSmoothedMarginalDensity
  calc
    _ ≤ ∫⁻ _z, ENNReal.ofReal (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^d) ∂R :=
      lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (vectorGaussianPDF_variance_le v z.2 y))
    _ = _ := by simp

/-- A positive-variance smoothed marginal has a measurable real density with
an explicit global bound, independent of its input law. -/
theorem varianceSmoothedMarginal_real_density {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (R : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ g : (Fin d → ℝ) → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y, g y ≤ ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^d) ∧
      (varianceSmoothedJoint R v).snd = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
  let f := varianceSmoothedMarginalDensity R v
  let b : ℝ := ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^d
  have hbound (y) : f y ≤ ENNReal.ofReal b := varianceSmoothedMarginalDensity_le R v y
  have hfin (y) : f y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound y)
  refine ⟨fun y => (f y).toReal, (varianceSmoothedMarginalDensity_measurable R v).ennreal_toReal,
    (fun _ => ENNReal.toReal_nonneg), ?_, ?_⟩
  · intro y
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound y)
    rw [ENNReal.toReal_ofReal hb0] at hh
    exact hh
  · rw [varianceSmoothedMarginal_eq_withDensity R v hv]
    apply withDensity_congr_ae
    exact Filter.Eventually.of_forall (fun y => (ENNReal.ofReal_toReal (hfin y)).symm)

open Lean in
run_cmd do
  for decl in #[``varianceSmoothedMarginalDensity_measurable, ``varianceSmoothedMarginal_eq_withDensity,
      ``varianceSmoothedMarginalDensity_le, ``varianceSmoothedMarginal_real_density] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
