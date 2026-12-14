import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonBias
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact bias–variance decomposition for the Poisson count vector. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The normalized mean squared error on the independent Poisson count law
is the sum of the normalized variances and the squared normalized bias. -/
theorem poissonProduct_normalized_meanSquare_eq {S : ℕ} (r : Fin S → ℝ≥0)
    (F : Fin S → ℝ) (T : ℕ → ℝ)
    (hT : ∀ i, MemLp T 2 (poissonMeasure (r i))) :
    (∫ n : Fin S → ℕ, ((∑ i, (F i-T (n i)))/(S : ℝ))^2
      ∂Measure.pi (fun i => poissonMeasure (r i))) =
      (∑ i, variance T (poissonMeasure (r i)))/(S : ℝ)^2 +
        ((∑ i, (F i-∫ k, T k ∂poissonMeasure (r i)))/(S : ℝ))^2 := by
  let ν (i : Fin S) := poissonMeasure (r i)
  let μ := Measure.pi ν
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => inferInstanceAs (IsProbabilityMeasure (poissonMeasure (r i)))
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  let Y (n : Fin S → ℕ) := ∑ i, T (n i)
  let M := ∑ i, F i
  let Z (n : Fin S → ℕ) := (M - Y n)/(S : ℝ)
  have hi (i : Fin S) : MemLp (fun n : Fin S → ℕ => T (n i)) 2 μ :=
    (hT i).comp_measurePreserving (measurePreserving_eval ν i)
  have hY : MemLp Y 2 μ := memLp_finsetSum _ (fun i _ => hi i)
  have hZ : MemLp Z 2 μ := by
    simpa only [Z, div_eq_mul_inv, Pi.sub_apply] using ((memLp_const M).sub hY).mul_const ((S : ℝ)⁻¹)
  have hIntegralY : (∫ n, Y n ∂μ) = ∑ i, ∫ k, T k ∂ν i := by
    unfold Y
    rw [integral_finsetSum Finset.univ (fun i _ => (hi i).integrable one_le_two)]
    exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hT i).aestronglyMeasurable
  have hIntegralZ : (∫ n, Z n ∂μ) = (∑ i, (F i-∫ k, T k ∂ν i))/(S : ℝ) := by
    unfold Z
    rw [integral_div, integral_sub (integrable_const M) (hY.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hIntegralY, Finset.sum_sub_distrib]
  have hvarY : variance Y μ = ∑ i, variance T (ν i) := by
    have he : Y = ∑ i : Fin S, fun n : Fin S → ℕ => T (n i) := by
      funext n
      simp only [Y, Finset.sum_apply]
    rw [he]
    exact variance_sum_pi (X := fun _ => T) hT
  have hvarZ : variance Z μ = (∑ i, variance T (ν i))/(S : ℝ)^2 := by
    unfold Z
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, variance_const_sub hY.aestronglyMeasurable, hvarY, inv_pow, mul_comm]
  have hz (n : Fin S → ℕ) : (∑ i, (F i-T (n i)))/(S : ℝ) = Z n := by
    rw [Finset.sum_sub_distrib]
  simp_rw [hz]
  change (∫ n, (Z n)^2 ∂μ) = (∑ i, variance T (ν i))/(S : ℝ)^2 +
        ((∑ i, (F i-∫ k, T k ∂ν i))/(S : ℝ))^2
  rw [← hvarZ, ← hIntegralZ, variance_eq_sub hZ]
  simp only [Pi.pow_apply, sub_add_cancel]

run_cmd do
  let axioms ← Lean.collectAxioms ``poissonProduct_normalized_meanSquare_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "poissonProduct_normalized_meanSquare_eq depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
