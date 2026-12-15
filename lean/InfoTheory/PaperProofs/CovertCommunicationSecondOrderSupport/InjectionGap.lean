import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellOverlap
import Mathlib.Data.Fintype.CardEmbedding

/-! Comparing sampling without replacement and independent sampling
for arbitrary signed functions of labelled active positions. -/

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A] {n w j : ℕ} {D : ℝ}

private theorem falling_cross (hwn : w ≤ n) (j : ℕ) :
    w.descFactorial j * n^j ≤ w^j * n.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (w - j) * n ≤ w * (n - j) := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm w j]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j hwn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
      mul_mul_mul_comm (w - j), mul_mul_mul_comm w]
    exact Nat.mul_le_mul hs ih

private theorem falling_gap (w j : ℕ) :
    ((w : ℝ)^j - w.descFactorial j) * w ≤ (w : ℝ)^j * (j : ℝ)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : (w.descFactorial j : ℝ) ≤ (w : ℝ)^j := by
      exact_mod_cast Nat.descFactorial_le_pow w j
    have hs : (w : ℝ) - ((w-j : ℕ) : ℝ) ≤ j := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show w ≤ j + (w-j) by omega)
    have hδ := mul_le_mul hs hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (w : ℝ)]
    calc
      _ = ((w : ℝ)^j - w.descFactorial j) * w * w +
          ((w : ℝ) - ((w-j : ℕ) : ℝ)) * w.descFactorial j * w := by ring
      _ ≤ (w : ℝ)^j * (j : ℝ)^2 * w + (j : ℝ) * (w : ℝ)^j * w :=
        add_le_add (mul_le_mul_of_nonneg_right ih (by positivity))
          (mul_le_mul_of_nonneg_right hδ (by positivity))
      _ = (w : ℝ)^j * w * ((j : ℝ)^2 + j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
        (by positivity)

private theorem embedding_sum_abs (hj : Fintype.card X = j) (hw : Fintype.card A = w)
    (H : (X → A) → ℝ) (hH : ∀ u, |H u| ≤ D^j) :
    |∑ u : X ↪ A, H u| ≤ (w.descFactorial j : ℝ) * D^j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun (u : X ↪ A) _ => hH u).trans_eq ?_)
  simp [Fintype.card_embedding_eq, hj, hw, nsmul_eq_mul]

/-- The coefficient under injective placement is bounded by the
independent-placement probability times the uniform bound on H. -/
theorem injection_average_bound (hj : Fintype.card X = j) (hw : Fintype.card A = w)
    (hn : 0 < n) (hwn : w ≤ n) (hjn : j ≤ n) (hD : 0 ≤ D)
    (H : (X → A) → ℝ) (hH : ∀ u, |H u| ≤ D^j) :
    |(∑ u : X ↪ A, H u) / (n.descFactorial j : ℝ)| ≤ ((w : ℝ)/n * D)^j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : (0 : ℝ) < n.descFactorial j := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hjn)
  have hr : (w.descFactorial j : ℝ) / n.descFactorial j ≤ (w : ℝ)^j / (n : ℝ)^j := by
    rw [div_le_div_iff₀ hp (pow_pos hn' _)]
    exact_mod_cast falling_cross hwn j
  rw [abs_div, abs_of_pos hp, mul_pow, div_pow]
  refine (div_le_div_of_nonneg_right (embedding_sum_abs hj hw H hH) hp.le).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hr (pow_nonneg hD _)

private theorem collision_sum_abs [DecidableEq X]
    (hj : Fintype.card X = j) (hw : Fintype.card A = w)
    (H : (X → A) → ℝ) (hH : ∀ u, |H u| ≤ D^j) :
    |(∑ u, H u) - ∑ u : X ↪ A, H u| ≤
      ((w : ℝ)^j - w.descFactorial j) * D^j := by
  classical
  let p (u : X → A) := Function.Injective u
  have he : (∑ u : {u // p u}, H u.val) = ∑ u : X ↪ A, H u :=
    Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding X A) _ _ (fun _ => rfl)
  have hc : Fintype.card {u // p u} = w.descFactorial j := by
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding X A),
      Fintype.card_embedding_eq, hj, hw]
  have hb : Fintype.card {u // ¬p u} = w^j - w.descFactorial j := by
    rw [Fintype.card_subtype_compl, hc, Fintype.card_fun, hw, hj]
  rw [← Fintype.sum_subtype_add_sum_subtype p H, he, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun u _ => hH u.val).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, hb, nsmul_eq_mul,
    Nat.cast_sub (Nat.descFactorial_le_pow _ _), Nat.cast_pow]

/-- Separate the change of normalization on injections from the mass
of all functions that repeat an active label. -/
private theorem average_difference {a b P W d N L : ℝ}
    (hd : 0 < d) (hdN : d ≤ N) (hcross : P * N ≤ W * d) (hL : 0 ≤ L)
    (ha : |a| ≤ P * L) (hb : |b - a| ≤ (W - P) * L) :
    |a / d - b / N| ≤ 2 * (W - P) * L / N := by
  have hN := hd.trans_le hdN
  have hscale : 0 ≤ N / d - 1 := sub_nonneg.mpr ((one_le_div hd).mpr hdN)
  have hgap : (N / d - 1) * P ≤ W - P := by
    rw [sub_mul, one_mul, sub_le_sub_iff_right, div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm N]
    exact hcross
  rw [show a / d - b / N = ((N / d - 1) * a - (b - a)) / N by field_simp; ring,
    abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hscale]
  have he := mul_le_mul_of_nonneg_left ha hscale
  rw [← mul_assoc] at he
  linarith only [he, hb, mul_le_mul_of_nonneg_right hgap hL]

/-- Coefficient comparison for an arbitrary signed test on the active
labels. The two coefficients coincide for orders zero and one. -/
theorem injection_gap [DecidableEq X]
    (hj : Fintype.card X = j) (hw : Fintype.card A = w)
    (hn : 0 < n) (hw₀ : 0 < w) (hwn : w ≤ n) (hjn : j ≤ n) (hD : 0 ≤ D)
    (H : (X → A) → ℝ) (hH : ∀ u, |H u| ≤ D^j) :
    |(∑ u : X ↪ A, H u) / (n.descFactorial j : ℝ) -
      (∑ u, H u) / (n : ℝ)^j| ≤
      if 2 ≤ j then 2 * ((w : ℝ)/n * D)^j * (j : ℝ)^2 / w else 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw₀
  have hp : (0 : ℝ) < n.descFactorial j := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hjn)
  have hdN : (n.descFactorial j : ℝ) ≤ (n : ℝ)^j := by
    exact_mod_cast Nat.descFactorial_le_pow n j
  have hc : (w.descFactorial j : ℝ) * (n : ℝ)^j ≤ (w : ℝ)^j * n.descFactorial j := by
    exact_mod_cast falling_cross hwn j
  refine (average_difference hp hdN hc (pow_nonneg hD _)
    (embedding_sum_abs hj hw H hH) (collision_sum_abs hj hw H hH)).trans ?_
  split
  · have h := mul_le_mul_of_nonneg_right (falling_gap w j) (pow_nonneg hD j)
    rw [mul_pow, div_pow]
    field_simp
    linarith only [h]
  · rename_i h
    rcases (show j = 0 ∨ j = 1 by omega) with h0 | h1
    · simp [h0]
    · simp [h1]

end

run_cmd do
  for result in #[``injection_average_bound, ``injection_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
