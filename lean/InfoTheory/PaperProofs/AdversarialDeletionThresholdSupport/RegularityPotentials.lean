import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative control of the density potential in all-subinterval regularity. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Mean of the child densities in the equal-width dyadic partition. -/
noncomputable def meanDensity {m : ℕ} (x : Fin m → ℝ) : ℝ := (∑ i, x i) / m

/-- The local loss of the square-root density potential at one parent block. -/
noncomputable def densityPotentialDrop {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (meanDensity x) - (∑ i, Real.sqrt (x i)) / m

private theorem densityPotentialDrop_identity {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i, (Real.sqrt (x i) - Real.sqrt (meanDensity x))^2) =
      2 * m * Real.sqrt (meanDensity x) * densityPotentialDrop x := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hmean : 0 ≤ meanDensity x := div_nonneg (Finset.sum_nonneg fun i _ => hx i) (by positivity)
  have he (i : Fin m) : (Real.sqrt (x i) - Real.sqrt (meanDensity x))^2 =
      x i - (2 * Real.sqrt (meanDensity x)) * Real.sqrt (x i) + meanDensity x := by
    nlinarith [Real.sq_sqrt (hx i), Real.sq_sqrt hmean]
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, densityPotentialDrop]
  rw [show (m : ℝ) * meanDensity x = ∑ i, x i by unfold meanDensity; field_simp]
  field_simp
  nlinarith [Real.sq_sqrt hmean, show (m : ℝ) * meanDensity x = ∑ i, x i by unfold meanDensity; field_simp]

private theorem meanDensity_pos_of_spread {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) {i : Fin m} {η : ℝ} (hη : 0 < η)
    (hspread : η ≤ |x i - meanDensity x|) : 0 < meanDensity x := by
  apply div_pos ?_ (by exact_mod_cast hm)
  by_contra! h
  have hsum : (∑ j, x j) = 0 := le_antisymm h (Finset.sum_nonneg fun j _ => hx j)
  have hxi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx j) (Finset.mem_univ i)
  rw [hsum] at hxi
  have hzero : x i = 0 := le_antisymm hxi (hx i)
  simp [hzero, meanDensity, hsum] at hspread
  linarith

/-- The equal-width density potential is nonincreasing under refinement. -/
theorem densityPotentialDrop_nonneg {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ densityPotentialDrop x := by
  by_cases hp : 0 < meanDensity x
  · have h := densityPotentialDrop_identity hm x hx
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 2 * (m : ℝ) * Real.sqrt (meanDensity x))
    rw [mul_comm (densityPotentialDrop x), ← h]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · have hs : (∑ i, x i) = 0 := by
      have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
      have hd : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have he := (div_le_iff₀ hd).mp (le_of_not_gt hp)
      exact le_antisymm (by simpa using he) hsum
    have hzero (i : Fin m) : x i = 0 := by
      apply le_antisymm _ (hx i)
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    simp [densityPotentialDrop, meanDensity, hzero]

/-- A child with a density discrepancy of at least `η` gives an explicit uniform
square-root potential loss. This supplies the positive constant in Proposition 3. -/
theorem densityPotentialDrop_ge_of_spread {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) {U η : ℝ} (hU : 0 < U) (hxU : ∀ i, x i ≤ U)
    (hη : 0 < η) (hspread : ∃ i, η ≤ |x i - meanDensity x|) :
    η^2 / (8 * m * (Real.sqrt U)^3) ≤ densityPotentialDrop x := by
  obtain ⟨i, hi⟩ := hspread
  let s := Real.sqrt (meanDensity x)
  let t := Real.sqrt U
  let d := Real.sqrt (x i) - s
  let E := ∑ j, (Real.sqrt (x j) - s)^2
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (meanDensity_pos_of_spread hm x hx hη hi)
  have ht₀ : 0 < t := Real.sqrt_pos.mpr hU
  have hs : s ≤ t := by
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hm').mpr
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hxU i)
    simpa [mul_comm, nsmul_eq_mul] using h
  have hd : η ≤ 2*t*|d| := calc
    _ ≤ |x i - meanDensity x| := hi
    _ = |d| * (Real.sqrt (x i) + s) := by
      have he : x i - meanDensity x = d * (Real.sqrt (x i) + s) := by
        dsimp [d, s]
        nlinarith [Real.sq_sqrt (hx i), Real.sq_sqrt (Real.sqrt_pos.mp hs₀).le]
      rw [he, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hs₀.le)]
    _ ≤ _ := by
      rw [mul_comm (2*t)]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt (hxU i)]) (abs_nonneg _)
  have hE : d^2 ≤ E := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
    sq_nonneg (Real.sqrt (x j) - s)) (Finset.mem_univ i)
  have hdrop : 0 ≤ densityPotentialDrop x := densityPotentialDrop_nonneg hm x hx
  have hEeq : E = 2 * m * s * densityPotentialDrop x := densityPotentialDrop_identity hm x hx
  have hE' : E ≤ 2 * m * t * densityPotentialDrop x := by
    rw [hEeq]
    apply mul_le_mul_of_nonneg_right _ hdrop
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 8 * (m : ℝ) * t^3)).mpr
  calc
    η^2 ≤ (2*t*|d|)^2 := pow_le_pow_left₀ hη.le hd 2
    _ = 4*t^2*d^2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ 4*t^2*(2*m*t*densityPotentialDrop x) :=
      mul_le_mul_of_nonneg_left (hE.trans hE') (by positivity)
    _ = _ := by ring

/-- A positive loss constant depending only on the stage, using the manuscript's
`2^l` equal-width children, bounded child density `2^(l+1)`, and tolerance `1/l`. -/
noncomputable def densityLossConstant (l : ℕ) : ℝ :=
  (1 / (l : ℝ))^2 / (8 * (2^l : ℕ) * (Real.sqrt (2^(l+1) : ℕ))^3)

theorem densityLossConstant_pos {l : ℕ} (hl : 0 < l) : 0 < densityLossConstant l := by
  unfold densityLossConstant
  positivity

theorem dyadic_densityPotentialDrop_ge {l : ℕ} (hl : 0 < l) (x : Fin (2^l) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hparent : meanDensity x ≤ 2)
    (hspread : ∃ i, 1 / (l : ℝ) ≤ |x i - meanDensity x|) :
    densityLossConstant l ≤ densityPotentialDrop x := by
  have hm : 0 < (2^l : ℕ) := by positivity
  have hm' : (0 : ℝ) < (2^l : ℕ) := Nat.cast_pos.mpr hm
  unfold densityLossConstant
  apply densityPotentialDrop_ge_of_spread hm x hx (by positivity) ?_ (by positivity) hspread
  intro i
  have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx j) (Finset.mem_univ i)
  have hparent' := (div_le_iff₀ hm').mp hparent
  have hUeq : (↑(2^(l+1) : ℕ) : ℝ) = 2 * ↑(2^l : ℕ) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  rw [hUeq]
  exact hsum.trans hparent'

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
