import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt

/-! The central binomial estimate and Pascal rate increment in Appendix A. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open Finset
open scoped BigOperators

private theorem centralBinom_square_bound (n : ℕ) :
    (Nat.centralBinom n : ℝ)^2 * (2 * (n : ℝ) + 1) ≤ (16 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hStep : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      push_cast
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < ((n : ℝ) + 1)^2)).mp
      rw [pow_succ]
      calc
        _ = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ))^2 * (2 * (n : ℝ) + 3) := by ring
        _ = (4 * (Nat.centralBinom n : ℝ)^2 * (2 * (n : ℝ) + 1)) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by rw [hStep]; ring
        _ ≤ (4 * (Nat.centralBinom n : ℝ)^2 * (2 * (n : ℝ) + 1)) *
            (4 * ((n : ℝ) + 1)^2) := by
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ ≤ _ := by
          have he := mul_le_mul_of_nonneg_right ih
            (by positivity : 0 ≤ 16 * ((n : ℝ) + 1)^2)
          convert he using 1 <;> ring

private theorem centralBinom_le (n : ℕ) :
    (Nat.centralBinom n : ℝ) ≤ (2 : ℝ)^(2 * n) / Real.sqrt (2 * (n : ℝ) + 1) := by
  have hPos : 0 < 2 * (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos.2 hPos)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hPos.le]
  convert centralBinom_square_bound n using 1
  rw [← pow_mul, show 2 * n * 2 = 4 * n by omega, pow_mul]
  norm_num

private theorem odd_choose_le_half_next (r n : ℕ) :
    ((2 * n + 1).choose r : ℝ) ≤ (Nat.centralBinom (n + 1) : ℝ) / 2 := by
  have h := Nat.choose_le_middle r (2 * n + 1)
  rw [show (2 * n + 1) / 2 = n by omega] at h
  have hf : Nat.centralBinom (n + 1) = 2 * (2 * n + 1).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ]
    rw [← Nat.choose_symm (show n + 1 ≤ 2 * n + 1 by omega),
      show 2 * n + 1 - (n + 1) = n by omega]
    omega
  rw [hf, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)]
  exact_mod_cast h

/-- The exact binomial bound in Lemma 9, for all admissible binomial indices. -/
theorem choose_le_two_pow_div_sqrt (N r : ℕ) :
    (N.choose r : ℝ) ≤ (2 : ℝ)^N / Real.sqrt ((N : ℝ) + 1) := by
  let n := N / 2
  have h : N = 2 * n ∨ N = 2 * n + 1 := by dsimp [n]; omega
  rcases h with h | h
  · rw [h, Nat.cast_mul, Nat.cast_ofNat]
    exact (Nat.cast_le.mpr (Nat.choose_le_centralBinom r n)).trans (centralBinom_le n)
  · rw [h]
    calc
      _ ≤ (Nat.centralBinom (n + 1) : ℝ) / 2 := odd_choose_le_half_next r n
      _ ≤ (2 : ℝ)^(2 * (n + 1)) / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1) / 2 :=
        div_le_div_of_nonneg_right (centralBinom_le (n + 1)) (by norm_num)
      _ = (2 : ℝ)^(2 * n + 1) / Real.sqrt (2 * (n : ℝ) + 3) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
        push_cast
        rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring]
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity)
        · positivity
        · apply Real.sqrt_le_sqrt
          push_cast
          linarith

/-- The binomial cumulative rate used in the statement of the main theorem. -/
noncomputable def binomialRate (n r : ℕ) : ℝ :=
  (∑ j ∈ range (r + 1), (n.choose j : ℝ)) / (2 : ℝ)^n

private theorem pascal_partial_sum (n r : ℕ) :
    (∑ j ∈ range (r + 1), ((n + 1).choose j : ℝ)) =
      2 * (∑ j ∈ range (r + 1), (n.choose j : ℝ)) - (n.choose r : ℝ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [sum_range_succ, sum_range_succ (f := fun j => (n.choose j : ℝ)), ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- The binomial rate decrement and its exact uniform bound from Lemma 9. -/
theorem binomialRate_pascal_step (n r : ℕ) :
    let gap := binomialRate n r - binomialRate (n + 1) r
    0 ≤ gap ∧ gap = (n.choose r : ℝ) / (2 : ℝ)^(n + 1) ∧
      gap ≤ 1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by
  have he : binomialRate n r - binomialRate (n + 1) r =
      (n.choose r : ℝ) / (2 : ℝ)^(n + 1) := by
    unfold binomialRate
    rw [pascal_partial_sum, pow_succ]
    have hd : (2 : ℝ)^n ≠ 0 := by positivity
    field_simp [hd]
    ring
  dsimp only
  rw [he]
  refine ⟨by positivity, rfl, ?_⟩
  calc
    _ ≤ ((2 : ℝ)^n / Real.sqrt ((n : ℝ) + 1)) / (2 : ℝ)^(n + 1) :=
      div_le_div_of_nonneg_right (choose_le_two_pow_div_sqrt n r) (by positivity)
    _ = _ := by
      rw [pow_succ]
      have hd : (2 : ℝ)^n ≠ 0 := by positivity
      field_simp [hd]

run_cmd do
  for result in #[``choose_le_two_pow_div_sqrt, ``binomialRate_pascal_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
