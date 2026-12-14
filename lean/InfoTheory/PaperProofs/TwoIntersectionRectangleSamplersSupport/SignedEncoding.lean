import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RectangleLaws
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The signed rectangle construction of total two-intersection systems. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

open Classical in
noncomputable def rectangleEntry {X Y : Type*} (R : Rectangle X Y) (x : X) (y : Y) : ℝ :=
  if Contains R x y then 1 else 0

def boolEntry (v : Bool) : ℝ := if v then 1 else 0

/-- On a total family the two intersection sizes encode the Boolean entry. -/
def Represents {X Y : Type*} (M : X → Y → Bool) (d a b : ℕ)
    (S : X → Finset (Fin d)) (T : Y → Finset (Fin d)) : Prop :=
  ∀ x y, ((S x) ∩ (T y)).card = if M x y then b else a

open Classical in
private noncomputable def paddedRectangle {X Y : Type*} [Fintype X] [Fintype Y]
    {p n : ℕ} (positive : Fin p → Rectangle X Y) (negative : Fin n → Rectangle X Y) :
    (Fin p ⊕ Fin n) × Bool → Rectangle X Y
  | (Sum.inl i, false) => positive i
  | (Sum.inl _, true) => (Finset.univ, Finset.univ)
  | (Sum.inr j, false) => ((negative j).1, (negative j).2ᶜ)
  | (Sum.inr j, true) => ((negative j).1ᶜ, Finset.univ)

private theorem positive_padded_sum {X Y : Type*} [Fintype X] [Fintype Y] {p n : ℕ}
    (P : Fin p → Rectangle X Y) (N : Fin n → Rectangle X Y) (i : Fin p) (x : X) (y : Y) :
    (∑ t : Bool, rectangleEntry (paddedRectangle P N (Sum.inl i, t)) x y) =
      rectangleEntry (P i) x y + 1 := by
  classical
  by_cases h : x ∈ (P i).1 ∧ y ∈ (P i).2 <;>
    simp [rectangleEntry, Contains, paddedRectangle, add_comm, h]

private theorem negative_padded_sum {X Y : Type*} [Fintype X] [Fintype Y] {p n : ℕ}
    (P : Fin p → Rectangle X Y) (N : Fin n → Rectangle X Y) (j : Fin n) (x : X) (y : Y) :
    (∑ t : Bool, rectangleEntry (paddedRectangle P N (Sum.inr j, t)) x y) =
      1 - rectangleEntry (N j) x y := by
  classical
  by_cases hX : x ∈ (N j).1 <;> by_cases hY : y ∈ (N j).2 <;>
    simp [rectangleEntry, Contains, paddedRectangle, hX, hY]

/-- Proposition 2. A signed sum with (u=p+n) terms yields a total
two-intersection representation with exactly (2u) available positions. -/
theorem signed_rectangle_total_encoding {X Y : Type*} [Fintype X] [Fintype Y] {p n : ℕ}
    (M : X → Y → Bool) (_hu : 1 ≤ p + n)
    (P : Fin p → Rectangle X Y) (N : Fin n → Rectangle X Y)
    (hM : ∀ x y, boolEntry (M x y) =
      (∑ i : Fin p, rectangleEntry (P i) x y) - ∑ j : Fin n, rectangleEntry (N j) x y) :
    ∃ (S : X → Finset (Fin (2 * (p + n)))) (T : Y → Finset (Fin (2 * (p + n)))),
      Represents M (2 * (p + n)) (p + n) (p + n + 1) S T := by
  classical
  let I := (Fin p ⊕ Fin n) × Bool
  let e : Fin (2 * (p + n)) ≃ I :=
    (Fintype.equivFinOfCardEq (by simp [I, mul_comm])).symm
  let R : Fin (2 * (p + n)) → Rectangle X Y := fun i => paddedRectangle P N (e i)
  let S : X → Finset (Fin (2 * (p + n))) := fun x => Finset.univ.filter (fun i => x ∈ (R i).1)
  let T : Y → Finset (Fin (2 * (p + n))) := fun y => Finset.univ.filter (fun i => y ∈ (R i).2)
  refine ⟨S, T, fun x y => ?_⟩
  have hsum : (∑ i : I, rectangleEntry (paddedRectangle P N i) x y) =
      ((p + n : ℕ) : ℝ) + boolEntry (M x y) := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp_rw [positive_padded_sum, negative_padded_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [hM x y]
    simp
    ring
  have he : (((S x ∩ T y).card : ℕ) : ℝ) = ∑ i, rectangleEntry (R i) x y := by
    have hfilter : (S x ∩ T y) = Finset.univ.filter (fun i => Contains (R i) x y) := by
      ext i
      rw [Finset.mem_filter]
      simp only [S, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Contains]
    rw [hfilter, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Contains (R i) x y <;> simp [h, rectangleEntry]
  rw [show (∑ i, rectangleEntry (R i) x y) =
      ∑ i : I, rectangleEntry (paddedRectangle P N i) x y from
        e.sum_comp (fun i => rectangleEntry (paddedRectangle P N i) x y), hsum] at he
  cases h : M x y <;> simp [boolEntry, h] at he ⊢ <;> exact_mod_cast he

/-- The unconditional rank bounds in Theorem 3(a). -/
theorem total_intersection_rank {X Y : Type*} [Fintype X] [Fintype Y] {d a b : ℕ}
    (M : X → Y → Bool) (hab : a < b) (S : X → Finset (Fin d)) (T : Y → Finset (Fin d))
    (h : Represents M d a b S T) :
    let A : Matrix X Y ℝ := fun x y => boolEntry (M x y)
    A.rank ≤ d + 1 ∧ (a = 0 → A.rank ≤ d) := by
  classical
  dsimp only
  let A : Matrix X Y ℝ := fun x y => boolEntry (M x y)
  let g : ℝ := (b : ℝ) - a
  have hg : g ≠ 0 := sub_ne_zero.mpr (Ne.symm (show (a : ℝ) < b by exact_mod_cast hab).ne)
  let U : Matrix X (Fin d) ℝ := fun x i => if i ∈ S x then 1 else 0
  let V : Matrix (Fin d) Y ℝ := fun i y => if i ∈ T y then 1 else 0
  have huv (x : X) (y : Y) : (∑ i, U x i * V i y) = ((S x ∩ T y).card : ℝ) := by
    have hset : Finset.univ.filter (fun i => i ∈ S x ∩ T y) = S x ∩ T y := by ext i; simp
    rw [← hset, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : i ∈ S x <;> by_cases ht : i ∈ T y <;> simp [U, V, hs, ht]
  have hfact (x : X) (y : Y) :
      ((S x ∩ T y).card : ℝ) / g - (a : ℝ) / g = A x y := by
    rw [h x y]
    cases hm : M x y <;> simp only [A, boolEntry, hm, Bool.false_eq_true, ↓reduceIte]
    · ring
    · rw [← sub_div]
      exact div_self hg
  let U' : Matrix X (Fin d ⊕ Unit) ℝ := fun x i => Sum.elim (fun i => U x i / g) (fun _ => 1) i
  let V' : Matrix (Fin d ⊕ Unit) Y ℝ := fun i y => Sum.elim (fun i => V i y) (fun _ => -(a : ℝ) / g) i
  have he : U' * V' = A := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [U', V', Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, huv, neg_div]
    exact hfact x y
  change A.rank ≤ d + 1 ∧ (a = 0 → A.rank ≤ d)
  constructor
  · rw [← he]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width U')
  · intro ha
    let W : Matrix X (Fin d) ℝ := fun x i => U x i / g
    have hw : W * V = A := by
      ext x y
      rw [Matrix.mul_apply]
      simp_rw [W, div_mul_eq_mul_div]
      rw [← Finset.sum_div, huv]
      simpa [ha] using hfact x y
    rw [← hw]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width W)

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
