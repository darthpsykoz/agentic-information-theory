import InfoTheory.PaperProofs.CodedTraceTwoPoint
import Mathlib.Algebra.BigOperators.Field

/-! The finite MAP steps of the coded trace converse. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open CodedTraceTwoPoint (mapMass map_mass_two_point)
open scoped BigOperators NNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The summed correct-decoding mass of a randomized decoder is bounded by the
same MAP mass as for a deterministic decoder. -/
theorem randomizedSuccessMass_le_mapMass (W : X → Y → ℝ≥0) (D : Y → X → ℝ≥0)
    (C : Finset X) (hD : ∀ y, ∑ x ∈ C, D y x ≤ 1) :
    (∑ y, ∑ x ∈ C, W x y * D y x) ≤ mapMass W := by
  classical
  unfold mapMass
  apply Finset.sum_le_sum
  intro y _
  calc
    _ ≤ ∑ x ∈ C, (Finset.univ.sup fun x => W x y) * D y x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Finset.le_sup (Finset.mem_univ x)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (hD y)

/-- The two-point MAP lemma in its normalized total-variation form. -/
theorem mapMass_le_twoPointTV [DecidableEq X] (W : X → Y → ℝ≥0)
    (hW : ∀ x, ∑ y, W x y = 1) {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    (mapMass W : ℝ) ≤ (Fintype.card X : ℝ) - 1 +
      (1 / 2 : ℝ) * ∑ y, |(W x₀ y : ℝ) - (W x₁ y : ℝ)| := by
  have hp := map_mass_two_point W hW hne
  have hreal : (mapMass W : ℝ) + 2 ≤
      (Fintype.card X : ℝ) + ∑ y, max (W x₀ y : ℝ) (W x₁ y : ℝ) := by
    exact_mod_cast hp
  have hmax (y : Y) : max (W x₀ y : ℝ) (W x₁ y : ℝ) =
      ((W x₀ y : ℝ) + (W x₁ y : ℝ) + |(W x₀ y : ℝ) - (W x₁ y : ℝ)|) / 2 := by
    rcases le_total (W x₀ y : ℝ) (W x₁ y : ℝ) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have h0 : ∑ y, (W x₀ y : ℝ) = 1 := by exact_mod_cast hW x₀
  have h1 : ∑ y, (W x₁ y : ℝ) = 1 := by exact_mod_cast hW x₁
  simp_rw [hmax, ← Finset.sum_div, Finset.sum_add_distrib, h0, h1] at hreal
  linarith

/-- The two-point total-variation upper bound on success mass for independent
uses of a block-revealed channel. -/
theorem randomizedProductSuccessMass_le_twoPointTV [DecidableEq X]
    (W : X → Y → ℝ≥0) (hW : ∀ x, ∑ y, W x y = 1) {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (k : ℕ) (D : (Fin k → Y) → (Fin k → X) → ℝ≥0) (C : Finset (Fin k → X))
    (hD : ∀ y, ∑ x ∈ C, D y x ≤ 1) :
    (↑(∑ y, ∑ x ∈ C, (∏ i, W (x i) (y i)) * D y x) : ℝ) ≤
      ((Fintype.card X : ℝ) - 1 +
        (1 / 2 : ℝ) * ∑ y, |(W x₀ y : ℝ) - (W x₁ y : ℝ)|) ^ k := by
  classical
  have : Nonempty X := ⟨x₀⟩
  have h := randomizedSuccessMass_le_mapMass (fun x y => ∏ i, W (x i) (y i)) D C hD
  rw [CodedTraceTwoPoint.map_mass_pi k W] at h
  exact (by exact_mod_cast h :
    (↑(∑ y, ∑ x ∈ C, (∏ i, W (x i) (y i)) * D y x) : ℝ) ≤ (mapMass W : ℝ) ^ k).trans
      (pow_le_pow_left₀ (by positivity) (mapMass_le_twoPointTV W hW hne) _)

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit
