import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The fair-binomial lower tail used in the directional-derivative bound. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open Finset
open scoped BigOperators

private theorem fair_bit_mgf_le (a : ℝ) : Real.exp (-a) + 1 ≤ 2 * Real.exp (-a/2 + a^2/8) := by
  have hC : Real.exp (-a) + 1 = 2 * Real.exp (-a/2) * Real.cosh (a/2) := by
    symm
    calc
      _ = Real.exp (-a/2) * Real.exp (a/2) + Real.exp (-a/2) * Real.exp (-(a/2)) := by
        rw [Real.cosh_eq]
        ring
      _ = Real.exp (-a) + 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show -a/2 + a/2 = 0 by ring,
          show -a/2 + -(a/2) = -a by ring, Real.exp_zero, add_comm]
  rw [hC, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert Real.cosh_le_exp_half_sq (a/2) using 1 <;> ring

/-- The sharp fair-binomial lower-tail exponent, proved directly from the
finite generating function and the hyperbolic-cosine moment bound. -/
theorem binomial_cumulative_lower_tail (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (hΔ : 0 ≤ (N : ℝ)/2 - (j : ℝ)) :
    (∑ k ∈ range (j+1), (N.choose k : ℝ)) ≤
      (2 : ℝ)^N * Real.exp (-2 * ((N : ℝ)/2 - (j : ℝ))^2 / (N : ℝ)) := by
  classical
  let Δ := (N : ℝ)/2 - (j : ℝ)
  let a := 4 * Δ / (N : ℝ)
  let K := ∑ k ∈ range (j+1), (N.choose k : ℝ)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) hΔ) hNp.le
  have hWeight : Real.exp (-a * (j : ℝ)) * K ≤ (Real.exp (-a)+1)^N := calc
    _ = ∑ k ∈ range (j+1), (N.choose k : ℝ) * Real.exp (-a * (j : ℝ)) := by
      unfold K
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_comm]
    _ ≤ ∑ k ∈ range (j+1), (N.choose k : ℝ) * Real.exp (-a * (k : ℝ)) := by
      apply sum_le_sum
      intro k hk
      have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hkj (neg_nonpos.mpr ha))) (by positivity)
    _ ≤ ∑ k ∈ range (N+1), (N.choose k : ℝ) * Real.exp (-a * (k : ℝ)) := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      simp only [one_pow, one_mul, ← Real.exp_nat_mul, mul_comm]
  change K ≤ _
  calc
    _ = Real.exp (a * (j : ℝ)) * (Real.exp (-a * (j : ℝ)) * K) := by
      rw [← mul_assoc, ← Real.exp_add, show a*(j:ℝ) + -a*(j:ℝ) = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (a * (j : ℝ)) * (Real.exp (-a)+1)^N :=
      mul_le_mul_of_nonneg_left hWeight (Real.exp_nonneg _)
    _ ≤ Real.exp (a * (j : ℝ)) * (2 * Real.exp (-a/2 + a^2/8))^N := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (fair_bit_mgf_le a) N) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm (Real.exp _), ← Real.exp_add]
      congr 2
      change a*(j:ℝ) + (N:ℝ)*(-a/2+a^2/8) = -2*Δ^2/(N:ℝ)
      unfold a Δ
      field_simp [hNp.ne']
      ring

run_cmd do
  for result in #[``binomial_cumulative_lower_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
