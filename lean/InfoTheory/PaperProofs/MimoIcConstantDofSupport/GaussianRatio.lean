import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def gaussianLogRatio {n : ℕ} (a b y : Fin n → ℝ) : ℝ :=
  ∑ i, ((a i - b i) * (y i - a i) + (a i - b i)^2 / 2)

theorem vectorGaussianPDF_ratio {n : ℕ} (a b y : Fin n → ℝ) :
    vectorGaussianPDF a 1 y = vectorGaussianPDF b 1 y * Real.exp (gaussianLogRatio a b y) := by
  unfold vectorGaussianPDF gaussianLogRatio
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  have h : -(y i - a i)^2 / 2 = -(y i - b i)^2 / 2 +
      ((a i - b i) * (y i - a i) + (a i - b i)^2 / 2) := by ring
  rw [h, Real.exp_add]
  ring

theorem vectorGaussian_eq_withDensity_ratio {n : ℕ} (a b : Fin n → ℝ) :
    vectorGaussian a 1 = (vectorGaussian b 1).withDensity
      (fun y => ENNReal.ofReal (Real.exp (gaussianLogRatio a b y))) := by
  rw [vectorGaussian_eq_withDensity a (by norm_num), vectorGaussian_eq_withDensity b (by norm_num)]
  have hf : Measurable (fun y => ENNReal.ofReal (vectorGaussianPDF b 1 y)) := by
    unfold vectorGaussianPDF
    fun_prop
  have hg : Measurable (fun y => ENNReal.ofReal (Real.exp (gaussianLogRatio a b y))) := by
    unfold gaussianLogRatio
    fun_prop
  rw [← withDensity_mul volume hf hg]
  congr 1
  funext y
  change ENNReal.ofReal (vectorGaussianPDF a 1 y) =
    ENNReal.ofReal (vectorGaussianPDF b 1 y) * ENNReal.ofReal (Real.exp (gaussianLogRatio a b y))
  rw [vectorGaussianPDF_ratio a b y, ENNReal.ofReal_mul]
  exact Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)

theorem gaussianLogRatio_le {n : ℕ} (a b y : Fin n → ℝ)
    (h : ∀ i, |a i - b i| ≤ 1) :
    gaussianLogRatio a b y ≤ ∑ i, (|y i - a i| + 1) := by
  unfold gaussianLogRatio
  apply Finset.sum_le_sum
  intro i _
  have habs := h i
  have hsq : (a i - b i)^2 ≤ 1 := by
    have ht := sq_le_sq₀ (abs_nonneg (a i - b i)) (by norm_num : (0 : ℝ) ≤ 1)
    have := ht.mpr habs
    simpa only [sq_abs, one_pow] using this
  have hmul : (a i - b i) * (y i - a i) ≤ |y i - a i| := by
    calc
      _ ≤ |a i - b i| * |y i - a i| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * |y i - a i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = _ := one_mul _
  linarith

open Lean in
run_cmd do
  for decl in #[``vectorGaussianPDF_ratio, ``vectorGaussian_eq_withDensity_ratio,
      ``gaussianLogRatio_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
