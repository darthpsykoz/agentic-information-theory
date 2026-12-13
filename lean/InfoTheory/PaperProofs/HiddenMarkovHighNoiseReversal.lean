import Mathlib

/-!
# Path-reversal identity for the high-noise expansion of the binary HMP entropy rate

In the high-noise expansion of the entropy rate of the binary symmetric hidden Markov process,
the leading stationarity coefficients of the prediction moments are
`L i j = choose (2i) (2j)` for `j ≤ i` and `L i j = choose (2j-2) (2i-2)` for `j > i ≥ 1`,
and the entropy weights are `w i = 1 / (2i (2i-1))`. The pole computation reverses descending
paths using the detailed-balance identity `w i * L i j = w j * L j i` for `1 ≤ i < j`.
This file proves that identity over `ℚ` (with `i = k+1`, `j = k+1+d`), and the value
`L i 0 = 1` used for the reversed first step.
-/

namespace InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal

/-- Entropy weight `w i = 1/(2i(2i-1))` of `t^i m_i` in `ln 2 - H`. -/
def w (i : ℕ) : ℚ := 1 / ((2 * i : ℚ) * (2 * i - 1))

/-- Leading coefficient of the stationarity matrix. -/
def L (i j : ℕ) : ℚ :=
  if j ≤ i then (Nat.choose (2 * i) (2 * j) : ℚ) else (Nat.choose (2 * j - 2) (2 * i - 2) : ℚ)

/-- Detailed balance `w i * L i j = w j * L j i` for `1 ≤ i < j`,
written with `i = k + 1`, `j = k + 1 + (d + 1)`. -/
theorem detailed_balance (k d : ℕ) :
    w (k + 1) * L (k + 1) (k + 1 + (d + 1))
      = w (k + 1 + (d + 1)) * L (k + 1 + (d + 1)) (k + 1) := by
  have h1 : ¬ (k + 1 + (d + 1) ≤ k + 1) := by omega
  have h2 : k + 1 ≤ k + 1 + (d + 1) := by omega
  simp only [L, h1, h2, ↓reduceIte, w]
  have e1 : 2 * (k + 1 + (d + 1)) - 2 = 2 * k + 2 * d + 2 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [e1, e2]
  have c1 : 2 * k ≤ 2 * k + 2 * d + 2 := by omega
  have c2 : 2 * (k + 1) ≤ 2 * (k + 1 + (d + 1)) := by omega
  rw [Nat.cast_choose ℚ c1, Nat.cast_choose ℚ c2]
  have s1 : 2 * k + 2 * d + 2 - 2 * k = 2 * d + 2 := by omega
  have s2 : 2 * (k + 1 + (d + 1)) - 2 * (k + 1) = 2 * d + 2 := by omega
  rw [s1, s2]
  have f1 : (2 * (k + 1 + (d + 1))).factorial
      = (2 * k + 2 * d + 4) * ((2 * k + 2 * d + 3) * (2 * k + 2 * d + 2).factorial) := by
    rw [show 2 * (k + 1 + (d + 1)) = (2 * k + 2 * d + 2) + 1 + 1 by ring]
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have f2 : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  rw [f1, f2]
  have p1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((2 * k + 2 * d + 2).factorial : ℚ) ≠ 0 := by positivity
  have p3 : ((2 * d + 2).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  have q1 : (2 * ((k : ℚ) + 1) - 1) ≠ 0 := by
    have : (0 : ℚ) < 2 * ((k : ℚ) + 1) - 1 := by
      have : (0 : ℚ) ≤ k := by positivity
      linarith
    exact ne_of_gt this
  have q2 : (2 * ((k : ℚ) + 1 + (d + 1)) - 1) ≠ 0 := by
    have : (0 : ℚ) < 2 * ((k : ℚ) + 1 + (d + 1)) - 1 := by
      have : (0 : ℚ) ≤ k := by positivity
      have : (0 : ℚ) ≤ d := by positivity
      linarith
    exact ne_of_gt this
  have q3 : (2 * ((k : ℚ) + 1)) ≠ 0 := by positivity
  have q4 : (2 * ((k : ℚ) + 1 + (d + 1))) ≠ 0 := by positivity
  field_simp
  ring

/-- The reversed first step out of `0` has coefficient one: `L i 0 = 1`. -/
theorem L_to_zero (i : ℕ) : L i 0 = 1 := by
  simp [L]

/-- The diagonal leading coefficient is one: `L i i = 1` (so loops cost at least one order). -/
theorem L_diag (i : ℕ) : L i i = 1 := by
  simp [L]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError m!"{name} depends on non-standard axiom {ax}"
      checked := checked + 1
  if checked == 0 then
    throwError "The HMP reversal axiom guard found no theorems."
  logInfo m!"HMP reversal axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal
