import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FlipBound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FlipMono
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SymmetricPower

/-! A finite comparison for the binary TV and missed-detection converse.
A symmetric test loses at most a constant times the weight shortfall divided
by the square root of the blocklength. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n : ℕ}

/-- Test power on the uniform shell of weight w. Only weights at most n are used. -/
noncomputable def shellPower (W : DMC Bool Z) (T : (Fin n → Z) → ℝ) (w : ℕ) : ℝ :=
  if hw : w ≤ n then ∑ z, (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf z * T z
  else 0

theorem shellPower_word (W : DMC Bool Z) (T : (Fin n → Z) → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ y, T (y ∘ σ) = T y)
    (S : Finset (Fin n)) {k : ℕ} (hs : S.card = k) :
    (∑ z, wordMass W S z * T z) = shellPower W T k := by
  have hk : k ≤ n := by simpa [hs] using card_le_univ S
  rw [shellPower, dite_eq_left hk]
  exact symmetric_word_power W T hsym S hk hs

private theorem support_of_lt {k : ℕ} (hk : k < n) :
    ∃ S : Finset (Fin n), S.card = k ∧ 0 < Sᶜ.card := by
  obtain ⟨S, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
    (by simpa using hk.le)
  exact ⟨S, hs, by rw [card_compl, Fintype.card_fin, hs]; omega⟩

/-- Bound the increment by summing the same difference over every inactive
coordinate. In the lower half of the weight range there are at least n/2 of them. -/
theorem shellPower_step (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (T : (Fin n → Z) → ℝ) (ht₀ : ∀ z, 0 ≤ T z) (ht₁ : ∀ z, T z ≤ 1)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ y, T (y ∘ σ) = T y)
    {k : ℕ} (hk : k < n) (hk' : 2*k ≤ n) :
    shellPower W T (k+1) - shellPower W T k ≤
      √(2 * chiSqDivergence (dmcRow W true) (dmcRow W false)) / √n := by
  obtain ⟨S, hs, hc⟩ := support_of_lt hk
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let c : ℝ := Sᶜ.card
  have hcp : 0 < c := Nat.cast_pos.mpr hc
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : (n : ℝ) ≤ 2*c := by
    have hc' : n ≤ 2*Sᶜ.card := by rw [card_compl, Fintype.card_fin, hs]; omega
    dsimp only [c]
    exact_mod_cast hc'
  have h : c * (shellPower W T (k+1) - shellPower W T k) ≤ √(c * χ) := by
    refine le_trans (le_of_eq ?_) (sum_flip_le_sqrt W h₀ S T ht₀ ht₁)
    dsimp only [c]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [shellPower_word W T hsym S hs, shellPower_word W T hsym (insert i S)
      (show (insert i S).card = k+1 by rw [card_insert_of_notMem (mem_compl.mp hi), hs])]
  apply le_of_mul_le_mul_left _ hcp
  refine h.trans ?_
  change √(c * χ) ≤ c * (√(2 * χ) / √n)
  rw [← mul_div_assoc, le_div_iff₀ (sqrt_pos.mpr hn), sqrt_mul hcp.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ √c * √χ * (√2 * √c) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact sqrt_le_sqrt hn'
    _ = _ := by rw [show √c * √χ * (√2 * √c) = (√c)^2 * (√2 * √χ) by ring, sq_sqrt hcp.le]

/-- The loss is one-sided because replacing an innocent symbol with an active
one increases the power of any test monotone in each likelihood ratio. -/
theorem shellPower_shortfall (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (T : (Fin n → Z) → ℝ) (ht₀ : ∀ z, 0 ≤ T z) (ht₁ : ∀ z, T z ≤ 1)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ y, T (y ∘ σ) = T y)
    (hm : ∀ (i : Fin n) (z : Fin n → Z) (a b : Z),
      W.trans true a / W.trans false a ≤ W.trans true b / W.trans false b →
        T (Function.update z i a) ≤ T (Function.update z i b))
    {k w : ℕ} (hk : k ≤ n) (hw : 2*w ≤ n) :
    shellPower W T w ≤ shellPower W T k +
      (√(2 * chiSqDivergence (dmcRow W true) (dmcRow W false)) / √n) * max ((w : ℝ) - k) 0 := by
  rcases le_total k w with hkw|hwk
  · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hkw))]
    induction w, hkw using Nat.le_induction with
    | base => simp
    | succ w _ ih =>
      have h := shellPower_step W h₀ T ht₀ ht₁ hsym (k := w) (by omega) (by omega)
      rw [Nat.cast_succ]
      linarith only [h, ih (by omega)]
  · rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hwk)), mul_zero, add_zero]
    induction k, hwk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      obtain ⟨S, hs, hc⟩ := support_of_lt (show k < n by omega)
      obtain ⟨i, hi⟩ := card_pos.mp hc
      have h := flip_power_mono W h₀ T hm S i
      rw [shellPower_word W T hsym S hs, shellPower_word W T hsym (insert i S)
        (show (insert i S).card = k+1 by rw [card_insert_of_notMem (mem_compl.mp hi), hs])] at h
      exact (ih (by omega)).trans h

run_cmd do
  for result in #[``shellPower_word, ``shellPower_step, ``shellPower_shortfall] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
