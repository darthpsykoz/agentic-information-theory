import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact midpoint error for rectangular convolution counts

This verifies the integer midpoint inequalities in the two-summand discrete entropy
power attempt. The trapezoid mass is scaled by four so that all calculations are integral.
-/

namespace InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport

open scoped BigOperators

/-- Midpoint sum for the chains in an `a` by `b` rectangle. -/
def rectangleMidpointSum (a b : ℕ) (k : ℤ) : ℤ :=
  ∑ i ∈ Finset.range a, min k ((a : ℤ) + b - 1 - 2 * (i : ℤ))

private def positiveSquare (t : ℤ) : ℤ := max t 0 ^ 2

/-- Four times the closed-form mass of a nonnegative-width centered interval in the convolution trapezoid. -/
def rectangleMassFour (a b : ℕ) (k : ℤ) : ℤ :=
  4 * (a : ℤ) * b - positiveSquare ((a : ℤ) + b - k) +
    positiveSquare ((b : ℤ) - a - k)

private theorem rectangleMidpointSum_succ (a b : ℕ) (k : ℤ) :
    rectangleMidpointSum (a + 1) (b + 1) k =
      rectangleMidpointSum a b k + min k ((a : ℤ) + b + 1) := by
  unfold rectangleMidpointSum
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  · congr 1
    ring

private theorem positiveSquare_step (t : ℤ) :
    positiveSquare t - positiveSquare (t - 2) - 4 * max (t - 1) 0 =
      if t = 1 then 1 else 0 := by
  unfold positiveSquare
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have h₀ : t ≤ 0 := by omega
    have h₁ : t - 1 ≤ 0 := by omega
    have h₂ : t - 2 ≤ 0 := by omega
    simp [max_eq_right h₀, max_eq_right h₁, max_eq_right h₂, ht.ne]
  · norm_num
  · have h₀ : 0 ≤ t := by omega
    have h₁ : 0 ≤ t - 1 := by omega
    have h₂ : 0 ≤ t - 2 := by omega
    simp only [max_eq_left h₀, max_eq_left h₁, max_eq_left h₂, ht.ne', ite_false]
    ring

private theorem positiveSquare_shifted_step (t : ℤ) :
    0 ≤ 4 * max (t - 1) 0 - positiveSquare (t - 1) + positiveSquare (t - 3) := by
  unfold positiveSquare
  by_cases h₁ : t ≤ 1
  · have h₀ : t - 1 ≤ 0 := by omega
    have h₂ : t - 3 ≤ 0 := by omega
    simp [max_eq_right h₀, max_eq_right h₂]
  by_cases h₂ : t = 2
  · norm_num [h₂]
  have h₃ : 0 ≤ t - 3 := by omega
  have h₀ : 0 ≤ t - 1 := by omega
  simp only [max_eq_left h₀, max_eq_left h₃]
  have h : 4 * (t - 1) - (t - 1) ^ 2 + (t - 3) ^ 2 = 4 := by ring
  rw [h]
  decide

private theorem rectangleMassFour_succ (a b : ℕ) (k : ℤ) :
    rectangleMassFour (a + 1) (b + 1) k - rectangleMassFour a b k =
      4 * ((a : ℤ) + b + 1) -
        positiveSquare ((a : ℤ) + b + 2 - k) + positiveSquare ((a : ℤ) + b - k) := by
  unfold rectangleMassFour
  push_cast
  rw [show (a : ℤ) + 1 + ((b : ℤ) + 1) - k = (a : ℤ) + b + 2 - k by ring,
      show (b : ℤ) + 1 - ((a : ℤ) + 1) - k = (b : ℤ) - a - k by ring]
  ring

private theorem rectangleMidpointError_succ (a b : ℕ) (k : ℤ) :
    4 * rectangleMidpointSum (a + 1) (b + 1) k - rectangleMassFour (a + 1) (b + 1) k =
      (4 * rectangleMidpointSum a b k - rectangleMassFour a b k) +
        (if (a : ℤ) + b + 2 - k = 1 then 1 else 0) := by
  let t : ℤ := (a : ℤ) + b + 2 - k
  have h := positiveSquare_step t
  have hm : min k ((a : ℤ) + b + 1) = (a : ℤ) + b + 1 - max (t - 1) 0 := by
    dsimp [t]
    omega
  rw [rectangleMidpointSum_succ, hm]
  have hmass := rectangleMassFour_succ a b k
  change _ - _ = 4 * ((a : ℤ) + b + 1) - positiveSquare t +
    positiveSquare ((a : ℤ) + b - k) at hmass
  rw [show (a : ℤ) + b - k = t - 2 by dsimp [t]; ring] at hmass
  change _ = _ + (if t = 1 then 1 else 0)
  linarith

/-- The midpoint error is exactly one quarter when the trapezoid has an interior
half-integer kink, and zero otherwise. This is the identity scaled by four. -/
theorem rectangleMidpointError (a b : ℕ) (k : ℤ) (hab : a ≤ b) :
    4 * rectangleMidpointSum a b k - rectangleMassFour a b k =
      if 0 < (a : ℤ) + b - k ∧ (b : ℤ) - a - k ≤ 0 ∧
        ((a : ℤ) + b - k) % 2 = 1 then 1 else 0 := by
  induction a generalizing b with
  | zero =>
    simp [rectangleMidpointSum, rectangleMassFour]
    omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [rectangleMidpointError_succ, ih b (by omega)]
      push_cast
      omega

/-- Increasing the interval width by one makes its scaled mass dominate the
scaled midpoint sum at the original width. -/
theorem rectangleMidpoint_le_massFour_succ (a b : ℕ) (k : ℤ) (hab : a ≤ b) :
    4 * rectangleMidpointSum a b k ≤ rectangleMassFour a b (k + 1) := by
  induction a generalizing b with
  | zero => simp [rectangleMidpointSum, rectangleMassFour]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [rectangleMidpointSum_succ]
      let t : ℤ := (a : ℤ) + b + 2 - k
      have hm : min k ((a : ℤ) + b + 1) = (a : ℤ) + b + 1 - max (t - 1) 0 := by
        dsimp [t]
        omega
      rw [hm]
      have hmass := rectangleMassFour_succ a b (k + 1)
      rw [show (a : ℤ) + b + 2 - (k + 1) = t - 1 by dsimp [t]; ring,
          show (a : ℤ) + b - (k + 1) = t - 3 by dsimp [t]; ring] at hmass
      linarith [positiveSquare_shifted_step t, ih b (by omega)]

/-- The midpoint sum has nonnegative error at most one quarter, and lies below
the trapezoid mass at the next integer width. -/
theorem rectangleMidpoint_bounds (a b : ℕ) (k : ℤ) (hab : a ≤ b) :
    0 ≤ 4 * rectangleMidpointSum a b k - rectangleMassFour a b k ∧
      4 * rectangleMidpointSum a b k - rectangleMassFour a b k ≤ 1 ∧
      4 * rectangleMidpointSum a b k ≤ rectangleMassFour a b (k + 1) := by
  refine ⟨?_, ?_, rectangleMidpoint_le_massFour_succ a b k hab⟩ <;>
    rw [rectangleMidpointError a b k hab] <;> split <;> decide

end InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport

run_cmd do
  for theoremName in
    [``InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.rectangleMidpointError,
     ``InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.rectangleMidpoint_le_massFour_succ,
     ``InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.rectangleMidpoint_bounds] do
    let axioms ← Lean.collectAxioms theoremName
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms: {extra}"
