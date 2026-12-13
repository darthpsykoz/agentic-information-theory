import Mathlib

/-! # Gaussian wiretap channel with a helper: algebra on the degraded line

Normalized model: Bob sees `Y = X + (1+d) J + N`, Eve (after division by `g`) sees
`E = X + J + τ N'`, with `N, N'` standard Gaussian, `‖X‖² ≤ P`, `‖J‖² ≤ Q`, `t2 = τ² = 1/g²`.
The line `d = 0` with `t2 > 1` is the physically degraded case.  With `C x = (1/2) log (1+x)`:

* `chain_identity`: `C(Q/t2) + C(P/(t2+Q)) = C((P+Q)/t2)`.  Hence the Tang–Liu–Spasojević–Poor
  rate `C(P+Q) - C(Q/t2) - C(P/(t2+Q))` equals the Sato value `C(P+Q) - C((P+Q)/t2)`
  (`tang_eq_sato`).
* `bob_constraint_iff`: Bob's single-user constraint `C(P+Q) - C(Q/t2) ≤ C(P)` holds iff
  `t2 ≤ 1 + P` (for `Q > 0`).
* `sato_gt_main_iff`: the Sato value exceeds the main-channel capacity `C(P)` iff
  `Q (t2 - 1 - P) > P (1 + P)`.
* `fixed_coupling_gap`: the argument of the linear-estimator Sato bound at the `d = 0`
  optimal coupling (`ρ τ = 1`, `ρ² = 1/t2`) and estimator `k = (1+S)/(S+t2)` equals the
  argument of the Tang rate at `d` plus `t2 d² Q (1+S) / ((S+t2)(t2-1))`.

These are the finite algebraic steps of the attempt
`2026-12-12-claude-opus-5-5-degraded-line`; the information-theoretic steps are not formalized.
-/

namespace InfoTheory.PaperProofs.GaussianHelperDegradedLine

open Real

/-- Gaussian capacity function in nats, `C x = (1/2) log (1 + x)`. -/
noncomputable def C (x : ℝ) : ℝ := (1 / 2) * Real.log (1 + x)

theorem chain_identity (P Q t2 : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 < t2) :
    C (Q / t2) + C (P / (t2 + Q)) = C ((P + Q) / t2) := by
  unfold C
  have h1 : 0 < 1 + Q / t2 := by positivity
  have h2 : 0 < 1 + P / (t2 + Q) := by positivity
  rw [← mul_add, ← Real.log_mul h1.ne' h2.ne']
  congr 2
  field_simp
  ring

theorem tang_eq_sato (P Q t2 : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 < t2) :
    C (P + Q) - C (Q / t2) - C (P / (t2 + Q)) = C (P + Q) - C ((P + Q) / t2) := by
  rw [← chain_identity P Q t2 hP hQ ht]; ring

theorem bob_constraint_iff (P Q t2 : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (ht : 0 < t2) :
    C (P + Q) - C (Q / t2) ≤ C P ↔ t2 ≤ 1 + P := by
  unfold C
  have ha : 0 < 1 + (P + Q) := by linarith
  have hb : 0 < 1 + Q / t2 := by positivity
  have hc : 0 < 1 + P := by linarith
  have key : (1 / 2) * Real.log (1 + (P + Q)) - (1 / 2) * Real.log (1 + Q / t2)
      ≤ (1 / 2) * Real.log (1 + P) ↔ Real.log (1 + (P + Q)) ≤ Real.log ((1 + P) * (1 + Q / t2)) := by
    rw [Real.log_mul hc.ne' hb.ne']
    constructor <;> intro h <;> linarith
  rw [key, Real.log_le_log_iff ha (by positivity)]
  rw [show (1 + P) * (1 + Q / t2) = ((1 + P) * (t2 + Q)) / t2 by field_simp]
  rw [le_div_iff₀ ht]
  constructor
  · intro h
    have : Q * t2 ≤ Q * (1 + P) := by nlinarith
    exact le_of_mul_le_mul_left this hQ
  · intro h
    nlinarith

theorem sato_gt_main_iff (P Q t2 : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 < t2) :
    C P < C (P + Q) - C ((P + Q) / t2) ↔ P * (1 + P) < Q * (t2 - 1 - P) := by
  unfold C
  have ha : 0 < 1 + (P + Q) := by linarith
  have hb : 0 < 1 + (P + Q) / t2 := by positivity
  have hc : 0 < 1 + P := by linarith
  have key : (1 / 2) * Real.log (1 + P)
      < (1 / 2) * Real.log (1 + (P + Q)) - (1 / 2) * Real.log (1 + (P + Q) / t2)
      ↔ Real.log ((1 + P) * (1 + (P + Q) / t2)) < Real.log (1 + (P + Q)) := by
    rw [Real.log_mul hc.ne' hb.ne']
    constructor <;> intro h <;> linarith
  rw [key, Real.log_lt_log_iff (by positivity) ha]
  rw [show (1 + P) * (1 + (P + Q) / t2) = ((1 + P) * (t2 + P + Q)) / t2 by field_simp; ring]
  rw [div_lt_iff₀ ht]
  constructor <;> intro h <;> nlinarith

/-- Argument of the linear-estimator Sato bound: `Var(Y - k E) / Var(Y | X, J, E)` with noise
correlation `ρ` satisfying `ρ τ = 1`, so `Var(N - k τ N') = 1 - 2k + k² t2` and `1 - ρ² = 1 - 1/t2`. -/
noncomputable def satoArgFixed (P Q t2 d k : ℝ) : ℝ :=
  ((1 - k) ^ 2 * P + (1 + d - k) ^ 2 * Q + 1 - 2 * k + k ^ 2 * t2) / (1 - 1 / t2)

/-- Argument of the Tang rate at `d`: `(1 + P + (1+d)² Q) / (1 + (P+Q)/t2)`. -/
noncomputable def tangArg (P Q t2 d : ℝ) : ℝ := (1 + P + (1 + d) ^ 2 * Q) / (1 + (P + Q) / t2)

theorem fixed_coupling_gap (P Q t2 d : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 1 < t2) :
    satoArgFixed P Q t2 d ((1 + (P + Q)) / ((P + Q) + t2)) =
      tangArg P Q t2 d + t2 * d ^ 2 * Q * (1 + (P + Q)) / (((P + Q) + t2) * (t2 - 1)) := by
  unfold satoArgFixed tangArg
  have h1 : (t2 - 1) ≠ 0 := by linarith
  have h2 : (P + Q + t2) ≠ 0 := by linarith
  have h3 : t2 ≠ 0 := by linarith
  have h4 : (1 - 1 / t2) ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : t2 = 1 := by field_simp at h; linarith
    linarith
  have h5 : (1 + (P + Q) / t2) ≠ 0 := by positivity
  field_simp
  ring

run_cmd do
  for result in [``chain_identity, ``tang_eq_sato, ``bob_constraint_iff, ``sato_gt_main_iff,
      ``fixed_coupling_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianHelperDegradedLine
