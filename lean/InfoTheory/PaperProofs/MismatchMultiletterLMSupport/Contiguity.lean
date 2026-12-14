import InfoTheory.Core.Channels
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! The support-preserving change of measure in Lemma 1. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A redraw channel may use only outputs of positive probability in the original row. -/
def SupportedBy (V W : DMC X Y) : Prop :=
  ∀ x y, W.trans x y = 0 → V.trans x y = 0

/-- The redraw channel `(1 - t) W + t V`. -/
def redraw (W V : DMC X Y) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : DMC X Y where
  trans x y := (1 - t) * W.trans x y + t * V.trans x y
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (W.nonneg x y))
    (mul_nonneg ht.1 (V.nonneg x y))
  sum_one x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, W.sum_one, V.sum_one]
    ring

/-- One plus chi-square divergence of row `x`. Division at zero contributes zero. -/
noncomputable def rowSecondMoment (V W : DMC X Y) (x : X) : ℝ :=
  ∑ y, V.trans x y ^ 2 / W.trans x y

/-- The contiguity constant (D) of a support-preserving redraw channel. -/
noncomputable def contiguityConstant [Nonempty X] (V W : DMC X Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => rowSecondMoment V W x - 1)

private theorem row_redraw_secondMoment (W V : DMC X Y) (hV : SupportedBy V W)
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (x : X) :
    rowSecondMoment (redraw W V t ht) W x =
      1 + t ^ 2 * (rowSecondMoment V W x - 1) := by
  unfold rowSecondMoment
  calc
    _ = ∑ y, ((1 - t) ^ 2 * W.trans x y + 2 * (1 - t) * t * V.trans x y +
          t ^ 2 * (V.trans x y ^ 2 / W.trans x y)) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : W.trans x y = 0
      · simp [redraw, h, hV x y h]
      · dsimp [redraw]
        field_simp
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, W.sum_one, V.sum_one]
      ring

private theorem row_power_secondMoment (W V : DMC X Y) (n : ℕ) (x : Fin n → X) :
    rowSecondMoment (V.power n) (W.power n) x = ∏ i, rowSecondMoment V W (x i) := by
  classical
  unfold rowSecondMoment
  change (∑ y : Fin n → Y, (∏ i, V.trans (x i) (y i)) ^ 2 /
    (∏ i, W.trans (x i) (y i))) = _
  simp_rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  exact (Fintype.prod_sum (fun i y => V.trans (x i) y ^ 2 / W.trans (x i) y)).symm

private theorem event_sq_le_secondMoment (W V : DMC X Y) (hV : SupportedBy V W)
    (x : X) (A : Finset Y) :
    (∑ y ∈ A, V.trans x y) ^ 2 ≤ rowSecondMoment V W x * (∑ y ∈ A, W.trans x y) := by
  apply (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A
    (f := fun y => V.trans x y ^ 2 / W.trans x y) (g := W.trans x)
    (fun y _ => div_nonneg (sq_nonneg _) (W.nonneg x y)) (fun y _ => W.nonneg x y) ?_).trans
  · exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun y _ _ => div_nonneg (sq_nonneg _) (W.nonneg x y)))
      (Finset.sum_nonneg (fun y _ => W.nonneg x y))
  · intro y _
    by_cases h : W.trans x y = 0
    · simp [h, hV x y h]
    · rw [div_mul_cancel₀ _ h]

/-- The chi-square divergence of each support-preserving row is nonnegative. -/
theorem rowSecondMoment_ge_one (W V : DMC X Y) (hV : SupportedBy V W) (x : X) :
    1 ≤ rowSecondMoment V W x := by
  simpa only [V.sum_one, W.sum_one, one_pow, mul_one] using
    event_sq_le_secondMoment W V hV x Finset.univ

theorem contiguityConstant_nonneg [Nonempty X] (W V : DMC X Y) (hV : SupportedBy V W) :
    0 ≤ contiguityConstant V W := by
  classical
  let x : X := Classical.choice ‹Nonempty X›
  exact (sub_nonneg.mpr (rowSecondMoment_ge_one W V hV x)).trans
    (Finset.le_sup' (fun x => rowSecondMoment V W x - 1) (Finset.mem_univ x))

/-- Lemma 1 with any upper bound (D) on the row chi-square divergences. -/
theorem contiguity_bound (W V : DMC X Y) (hV : SupportedBy V W)
    (D : ℝ) (hD : ∀ x, rowSecondMoment V W x - 1 ≤ D)
    (n : ℕ) (hn : 0 < n) (τ : ℝ) (hτ : 0 ≤ τ ∧ τ ≤ √(n : ℝ))
    (x : Fin n → X) (A : Finset (Fin n → Y)) :
    let t := τ / √(n : ℝ)
    let ht : 0 ≤ t ∧ t ≤ 1 :=
      ⟨div_nonneg hτ.1 (Real.sqrt_nonneg _),
        (div_le_one (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).2 hτ.2⟩
    (∑ y ∈ A, ((redraw W V t ht).power n).trans x y) ≤
      Real.exp (τ ^ 2 * D / 2) * Real.sqrt (∑ y ∈ A, (W.power n).trans x y) := by
  classical
  dsimp only
  let t := τ / √(n : ℝ)
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨div_nonneg hτ.1 (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).2 hτ.2⟩
  let Vt := redraw W V t ht
  change (∑ y ∈ A, (Vt.power n).trans x y) ≤
    Real.exp (τ ^ 2 * D / 2) * Real.sqrt (∑ y ∈ A, (W.power n).trans x y)
  have hs : SupportedBy (Vt.power n) (W.power n) := by
    intro x' y h
    change (∏ i, W.trans (x' i) (y i)) = 0 at h
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Vt, redraw, hi, hV _ _ hi])
  have hmoment : rowSecondMoment (Vt.power n) (W.power n) x ≤ Real.exp (τ ^ 2 * D) := by
    rw [row_power_secondMoment]
    have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hcalc : (n : ℝ) * (t ^ 2 * D) = τ ^ 2 * D := by
      simp [t, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (t ^ 2 * D) := by
        apply Finset.prod_le_prod₀
        · exact fun i _ => Finset.sum_nonneg
            (fun y _ => div_nonneg (sq_nonneg _) (W.nonneg (x i) y))
        · intro i _
          rw [row_redraw_secondMoment W V hV, add_comm 1]
          exact (add_le_add_left (mul_le_mul_of_nonneg_left (hD (x i)) (sq_nonneg t)) 1).trans
            (Real.add_one_le_exp (t ^ 2 * D))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, hcalc]
  have hp : 0 ≤ ∑ y ∈ A, (W.power n).trans x y :=
    Finset.sum_nonneg (fun y _ => (W.power n).nonneg x y)
  have h := (event_sq_le_secondMoment (W.power n) (Vt.power n) hs x A).trans
    (mul_le_mul_of_nonneg_right hmoment hp)
  have hrhs : (Real.exp (τ ^ 2 * D / 2) * Real.sqrt (∑ y ∈ A, (W.power n).trans x y)) ^ 2 =
      Real.exp (τ ^ 2 * D) * (∑ y ∈ A, (W.power n).trans x y) := by
    rw [mul_pow, Real.sq_sqrt hp, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [← hrhs] at h
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) h

/-- The printed inequality of Lemma 1, specialized to `p = exp (τ² D / 2) √ε'`. -/
theorem contiguity [Nonempty X] (W V : DMC X Y) (hV : SupportedBy V W)
    {n : ℕ} (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ ≤ √(n : ℝ))
    (x : Fin n → X) (A : Finset (Fin n → Y)) {ε' : ℝ}
    (hA : (∑ y ∈ A, (W.power n).trans x y) ≤ ε') :
    let t := τ / √(n : ℝ)
    let ht : 0 ≤ t ∧ t ≤ 1 :=
      ⟨div_nonneg hτ.1.le (Real.sqrt_nonneg _),
        (div_le_one (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).2 hτ.2⟩
    let D := contiguityConstant V W
    (∑ y ∈ A, ((redraw W V t ht).power n).trans x y) ≤
      Real.exp (τ ^ 2 * D / 2) * Real.sqrt (∑ y ∈ A, (W.power n).trans x y) ∧
    Real.exp (τ ^ 2 * D / 2) * Real.sqrt (∑ y ∈ A, (W.power n).trans x y) ≤
      Real.exp (τ ^ 2 * D / 2) * Real.sqrt ε' := by
  classical
  exact ⟨contiguity_bound W V hV _ (fun x => Finset.le_sup' (f := fun x =>
    rowSecondMoment V W x - 1) (Finset.mem_univ x)) n hn τ ⟨hτ.1.le, hτ.2⟩ x A,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (Real.exp_nonneg _)⟩

end InfoTheory.PaperProofs.MismatchMultiletterLM
