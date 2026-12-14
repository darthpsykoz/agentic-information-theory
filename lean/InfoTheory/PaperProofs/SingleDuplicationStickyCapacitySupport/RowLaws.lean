import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic

/-! The actual binomial run-length channel and its moments. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

noncomputable section

/-- The output run length is the input length plus its number of duplicated bits. -/
def duplicationRow (p : Icc (0 : ℝ) 1) (n : ℕ) : Measure ℕ :=
  (binomial n p).map (n + ·)

instance (p : Icc (0 : ℝ) 1) (n : ℕ) : IsProbabilityMeasure (duplicationRow p n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

theorem duplicationRow_atom (p : Icc (0 : ℝ) 1) (n s : ℕ) :
    (duplicationRow p n).real {s} =
      if n ≤ s ∧ s ≤ 2*n then
        ((n.choose (s-n) : ℕ) : ℝ) * (p : ℝ)^(s-n) * (1-(p : ℝ))^(2*n-s)
      else 0 := by
  unfold duplicationRow
  rw [map_measureReal_apply (measurable_of_countable _) (MeasurableSet.singleton s)]
  by_cases hns : n ≤ s
  · have he : (fun k : ℕ => n+k) ⁻¹' {s} = {s-n} := by ext k; simp; omega
    rw [he, binomial_real_singleton]
    by_cases hs : s ≤ 2*n
    · rw [ite_eq_left ⟨hns, hs⟩, show n-(s-n) = 2*n-s by omega]
    · rw [ite_eq_right (fun h => hs h.2), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · have he : (fun k : ℕ => n+k) ⁻¹' {s} = ∅ := by ext k; simp; omega
    rw [he, ite_eq_right (fun h => hns h.1)]
    simp

theorem duplicationRow_top_atom (p : Icc (0 : ℝ) 1) (n : ℕ) :
    (duplicationRow p n).real {2*n} = (p : ℝ)^n := by
  rw [duplicationRow_atom, ite_eq_left ⟨by omega, le_rfl⟩, show 2*n-n = n by omega]
  simp

/-- Evaluation of the probability generating function of the actual row. -/
theorem duplicationRow_pgf (p : Icc (0 : ℝ) 1) (n : ℕ) (z : ℝ) :
    (∫ s, z^s ∂duplicationRow p n) =
      ((1-(p : ℝ))*z + (p : ℝ)*z^2)^n := by
  rw [duplicationRow, integral_map_of_stronglyMeasurable (measurable_of_countable _)
    (measurable_of_countable _).stronglyMeasurable, integral_binomial]
  simp_rw [smul_eq_mul, pow_add]
  have he : (1-(p : ℝ))*z + (p : ℝ)*z^2 = z * ((p : ℝ)*z + (1-(p : ℝ))) := by ring
  rw [he, mul_pow, add_pow, Finset.mul_sum, Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

/-- The actual conditional mean output length is `(1+p)n`. -/
theorem duplicationRow_mean (p : Icc (0 : ℝ) 1) (n : ℕ) :
    (∫ s, (s : ℝ) ∂duplicationRow p n) = (1+(p : ℝ))*n := by
  have hBin : HasLaw (fun s : ℕ => (s : ℝ)) ((binomial n p).map (Nat.cast : ℕ → ℝ)) (binomial n p) :=
    ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  have h := integral_of_hasLaw_binomial hBin
  rw [duplicationRow, integral_map_of_stronglyMeasurable (measurable_of_countable _)
    (measurable_of_countable _).stronglyMeasurable]
  simp_rw [Nat.cast_add]
  rw [integral_add (integrable_const _) (integrable_binomial _), integral_const, probReal_univ, one_smul, h]
  ring

end

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
