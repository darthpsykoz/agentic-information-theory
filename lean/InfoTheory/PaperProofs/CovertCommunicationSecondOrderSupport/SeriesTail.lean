import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the orthogonal subset bounds for sparse constant composition.
The tail starts at order two because the averaged one-coordinate rows agree. -/

open Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n w : ℕ} {C D : ℝ}

private theorem subset_card_series (n : ℕ) (f : ℕ → ℝ) :
    ∑ T : Finset (Fin n), f T.card =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * f j := by
  rw [← powerset_univ, sum_powerset]
  simp only [sum_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sparse_scale (hn : 0 < n) (hs : (w : ℝ) ≤ C * Real.sqrt n) (D : ℝ) :
    (n : ℝ) * ((w : ℝ) / n * D) ^ 2 ≤ (C * D) ^ 2 := by
  have h : (w : ℝ) ^ 2 ≤ C ^ 2 * n := by
    simpa [mul_pow, Real.sq_sqrt] using pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  rw [mul_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
  rw [div_pow]
  field_simp
  simpa only [mul_comm] using h

/-- Uniform bound for the full sum of squared subset norms, including the
constant term. It does not require a positive weight or a bound on D's sign. -/
theorem multishell_norm_sum (hn : 0 < n) (hs : (w : ℝ) ≤ C * Real.sqrt n) (D : ℝ) :
    (∑ T : Finset (Fin n), (((w : ℝ) / n * D) ^ T.card) ^ 2) ≤
      Real.exp ((C * D) ^ 2) := by
  let x := (w : ℝ) / n * D
  rw [subset_card_series n (fun j => (x ^ j) ^ 2)]
  calc
    _ = (x ^ 2 + 1) ^ n := by
      rw [add_pow]
      apply sum_congr rfl
      intro i _
      rw [one_pow, mul_one, mul_comm, ← pow_mul, ← pow_mul, Nat.mul_comm i 2]
    _ ≤ Real.exp (x ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (sparse_scale hn hs D)

private theorem tail_term (hn : 0 < n) (hw : 0 < w) (hD : 0 ≤ D) (j : ℕ) :
    let p := (w : ℝ) / n
    (n.choose (j + 2) : ℝ) *
      (2 * (p * D) ^ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2) / w) ^ 2 ≤
      (64 * D ^ 4 * p ^ 2) * ((16 * (n * (p * D) ^ 2)) ^ j / j.factorial) := by
  intro p
  have hp : 0 ≤ p := by unfold p; positivity
  have hchoose : (n.choose (j + 2) : ℝ) ≤ (n : ℝ) ^ (j + 2) / j.factorial := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_add_right j 2)
  have hj : ((j + 2 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
    exact_mod_cast (show j + 2 ≤ 2 ^ (j + 1) from Nat.lt_two_pow_self)
  have hc := pow_le_pow_left₀ (by positivity) hj 2
  have hb := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 2 * (p * D) ^ (j + 2))
  have hr := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) w)
  refine (mul_le_mul hchoose (pow_le_pow_left₀ (by positivity) hr 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  have hpw : (n : ℝ) * p = w := by
    unfold p
    field_simp
  have h16 : (16 : ℝ) ^ j = (2 ^ j : ℝ) ^ 4 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [pow_add, pow_add, pow_succ (2 : ℝ) j, mul_pow (16 : ℝ), h16]
  field_simp
  rw [← hpw]
  ring

/-- The squared collision estimates over orders at least two have an explicit
uniform O((w/n)²) bound. The proof allows any positive n and w
satisfying the square-root bound and any nonnegative D. -/
theorem multishell_sum (hn : 0 < n) (hw : 0 < w) (hD : 0 ≤ D)
    (hs : (w : ℝ) ≤ C * Real.sqrt n) :
    (∑ T : Finset (Fin n), if 2 ≤ T.card then
      (2 * ((w : ℝ) / n * D) ^ T.card * (T.card : ℝ) ^ 2 / w) ^ 2 else 0) ≤
      (64 * D ^ 4 * Real.exp (16 * (C * D) ^ 2)) * ((w : ℝ) / n) ^ 2 := by
  let p := (w : ℝ) / n
  let x := 16 * ((n : ℝ) * (p * D) ^ 2)
  let f (j : ℕ) : ℝ := if 2 ≤ j then
    (2 * (p * D) ^ j * (j : ℝ) ^ 2 / w) ^ 2 else 0
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have hx : 0 ≤ x := by unfold x; positivity
  have he : Real.exp x ≤ Real.exp (16 * (C * D) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sparse_scale hn hs D) (by positivity))
  rw [subset_card_series n f, show n + 1 = n - 1 + 1 + 1 by omega,
    sum_range_succ', sum_range_succ', h0, h1, mul_zero, mul_zero, add_zero, add_zero]
  calc
    _ ≤ ∑ j ∈ range (n - 1), 64 * D ^ 4 * p ^ 2 * (x ^ j / j.factorial) := by
      apply sum_le_sum
      intro j _
      dsimp only [f]
      rw [ite_eq_left (show 2 ≤ j + 1 + 1 by omega)]
      exact tail_term hn hw hD j
    _ ≤ 64 * D ^ 4 * p ^ 2 * Real.exp (16 * (C * D) ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg hx _).trans he)
        (by positivity)
    _ = _ := by unfold p; ring

end

run_cmd do
  for result in #[``multishell_norm_sum, ``multishell_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
