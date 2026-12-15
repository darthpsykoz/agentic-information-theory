import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothing

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- Conditional output density obtained by mixing translated Gaussian densities. -/
def smoothedConditionalDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (vectorGaussianPDF x 1 y) ∂R.condKernel γ

theorem smoothedConditionalDensity_measurable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) : Measurable (smoothedConditionalDensity R γ) := by
  unfold smoothedConditionalDensity
  apply Measurable.lintegral_prod_right' (ν := R.condKernel γ)
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (vectorGaussianPDF p.2 1 p.1))
  unfold vectorGaussianPDF
  fun_prop

/-- The conditional Gaussian mixture has this explicit Lebesgue density. -/
theorem smoothedConditional_eq_withDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) : smoothedConditional R γ = volume.withDensity (smoothedConditionalDensity R γ) := by
  ext A hA
  rw [smoothedConditional_apply R γ hA, withDensity_apply _ hA]
  have he (x : Fin n → ℝ) : vectorGaussian x 1 A =
      ∫⁻ y in A, ENNReal.ofReal (vectorGaussianPDF x 1 y) := by
    rw [vectorGaussian_eq_withDensity x (by norm_num : (1 : ℝ≥0) ≠ 0), withDensity_apply _ hA]
  simp_rw [he]
  simp_rw [← lintegral_indicator hA]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    by_cases hy : y ∈ A <;> simp [hy, smoothedConditionalDensity]
  · have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        A.indicator (fun y => ENNReal.ofReal (vectorGaussianPDF p.1 1 y)) p.2) := by
      apply Measurable.indicator _ (measurable_snd hA)
      unfold vectorGaussianPDF
      fun_prop
    exact hm.aemeasurable

/-- A uniform pointwise upper bound on every translated standard Gaussian density. -/
theorem vectorGaussianPDF_standard_le (x y : Fin n → ℝ) :
    vectorGaussianPDF x 1 y ≤ ((Real.sqrt (2*Real.pi))⁻¹)^n := by
  unfold vectorGaussianPDF
  calc
    _ ≤ ∏ _i : Fin n, (Real.sqrt (2*Real.pi))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact gaussianPDFReal_nonneg _ _ _
      · intro i _
        unfold gaussianPDFReal
        simp only [NNReal.coe_one, mul_one]
        have he : Real.exp (-(y i - x i)^2 / 2) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
        exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (mul_one _)
    _ = _ := by simp

/-- Every conditional Gaussian mixture has a uniform finite density bound. -/
theorem smoothedConditionalDensity_le (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) (y : Fin n → ℝ) :
    smoothedConditionalDensity R γ y ≤ ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^n) := by
  unfold smoothedConditionalDensity
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^n) ∂R.condKernel γ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (vectorGaussianPDF_standard_le x y))
    _ = _ := by simp

open Lean in
run_cmd do
  for decl in #[``smoothedConditionalDensity_measurable, ``smoothedConditional_eq_withDensity,
      ``vectorGaussianPDF_standard_le, ``smoothedConditionalDensity_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
