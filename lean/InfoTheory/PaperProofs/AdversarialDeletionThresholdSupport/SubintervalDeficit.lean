import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import Mathlib.Data.Finset.CastCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Interval boundary control for the sliding deficits in Proposition 3. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem slidingDeficit_term_bounds (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {c : ℝ} (hc : 0 ≤ c) (w x : ℕ) :
    0 ≤ max (c - windowZeroCount g x w / w) 0 ∧ max (c - windowZeroCount g x w / w) 0 ≤ c := by
  have h : 0 ≤ windowZeroCount g x w := Finset.sum_nonneg fun i _ => hg (x+i)
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg h (by positivity))) hc⟩

private theorem slidingDeficit_bounds (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {c : ℝ} (hc : 0 ≤ c) (B w : ℕ) (hw : 0 < w) :
    0 ≤ slidingDeficit g B c w ∧ slidingDeficit g B c w ≤ c * B := by
  unfold slidingDeficit
  constructor
  · exact Finset.sum_nonneg fun x _ => (slidingDeficit_term_bounds g hg hc w x).1
  · calc
      _ ≤ ∑ x ∈ Finset.range (B + 1 - w), c :=
        Finset.sum_le_sum fun x _ => (slidingDeficit_term_bounds g hg hc w x).2
      _ ≤ c * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show B + 1 - w ≤ B by omega)) hc

/-- The normalized sliding deficit can only increase when the interval grows. The
increase is bounded by the missing length times the threshold, including when the inner interval
is too short for any of the windows. -/
theorem slidingDeficit_subinterval_diff (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {c : ℝ} (hc : 0 ≤ c) {B a b w : ℕ} (hab : a + b ≤ B) :
    let δ := slidingDeficit g B c w - slidingDeficit (fun i => g (a + i)) b c w
    0 ≤ δ ∧ δ ≤ c * ((B : ℝ) - b) := by
  let f (x : ℕ) := max (c - windowZeroCount g x w / w) 0
  let s := Finset.range (B + 1 - w)
  let e := addRightEmbedding a
  let t := (Finset.range (b + 1 - w)).map e
  have hsub : t ⊆ s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have h := Finset.mem_range.mp hi
    apply Finset.mem_range.mpr
    change i + a < B + 1 - w
    omega
  have heval : slidingDeficit (fun i => g (a+i)) b c w = ∑ x ∈ t, f x := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have h : windowZeroCount (fun i => g (a+i)) x w = windowZeroCount g (e x) w := by
      simp [windowZeroCount, e, add_assoc, add_left_comm, add_comm]
    change max (c - windowZeroCount (fun i => g (a+i)) x w / w) 0 = f (e x)
    rw [h]
  dsimp only
  change 0 ≤ ((∑ x ∈ s, f x) - slidingDeficit (fun i => g (a+i)) b c w) ∧
    ((∑ x ∈ s, f x) - slidingDeficit (fun i => g (a+i)) b c w) ≤ c * ((B : ℝ) - b)
  have hsplit := Finset.sum_sdiff (f := f) hsub
  rw [heval, show (∑ x ∈ s, f x) - ∑ x ∈ t, f x = ∑ x ∈ s \ t, f x by linarith]
  constructor
  · exact Finset.sum_nonneg fun x _ => (slidingDeficit_term_bounds g hg hc w x).1
  · calc
      _ ≤ ∑ x ∈ s \ t, c := Finset.sum_le_sum fun x _ =>
        (slidingDeficit_term_bounds g hg hc w x).2
      _ = ((s \ t).card : ℝ) * c := by simp
      _ ≤ c * ((B : ℝ) - b) := by
        rw [mul_comm c]
        apply mul_le_mul_of_nonneg_right _ hc
        rw [← Nat.cast_sub (show b ≤ B by omega)]
        exact_mod_cast (show (s \ t).card ≤ B - b by
          simp only [Finset.card_sdiff_of_subset hsub, s, t, Finset.card_range, Finset.card_map]
          omega)

set_option maxHeartbeats 650000 in
/-- Expanding the union of full children by at most `2B/l` units gives the printed
progression-width bound from the estimate on that union. -/
theorem slidingDeficit_progression_of_inner (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {c : ℝ} (hc : 0 ≤ c) {B J U a b l w : ℕ} (hB : 0 < B) (hw : 0 < w)
    (_ha : a + J ≤ B) (hb : b + U ≤ J)
    (hmissing : (J : ℝ) - U ≤ 2 * (B : ℝ) / l)
    (hinner : |slidingDeficit (fun i => g (a+b+i)) U c w -
      U / (B : ℝ) * slidingDeficit g B c w| ≤ c * ((B : ℝ) / l + 2*w)) :
    |slidingDeficit (fun i => g (a+i)) J c w -
      J / (B : ℝ) * slidingDeficit g B c w| ≤ c * (5 * (B : ℝ) / l + 2*w) := by
  let fI := slidingDeficit g B c w
  let fJ := slidingDeficit (fun i => g (a+i)) J c w
  let fU := slidingDeficit (fun i => g (a+b+i)) U c w
  let m : ℝ := (J : ℝ) - U
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hm : 0 ≤ m := sub_nonneg.mpr (by exact_mod_cast (show U ≤ J by omega))
  have hsub := slidingDeficit_subinterval_diff (fun i => g (a+i)) (fun _ => hg _) hc (w := w) hb
  have hd : 0 ≤ fJ - fU ∧ fJ - fU ≤ c*m := by simpa [fJ, fU, m, add_assoc] using hsub
  have hI := slidingDeficit_bounds g hg hc B w hw
  have hscaled : 0 ≤ m / (B : ℝ) * fI ∧ m / (B : ℝ) * fI ≤ c*m := by
    refine ⟨mul_nonneg (div_nonneg hm hB'.le) hI.1, ?_⟩
    calc
      _ ≤ m / (B : ℝ) * (c * B) := mul_le_mul_of_nonneg_left hI.2 (div_nonneg hm hB'.le)
      _ = _ := by field_simp
  have hshift : fJ - J / (B : ℝ) * fI = (fJ - fU) + (fU - U / (B : ℝ) * fI) - m / (B : ℝ) * fI := by
    dsimp [m]
    ring
  change |fJ - J / (B : ℝ) * fI| ≤ _
  rw [hshift]
  calc
    _ ≤ |fJ - fU| + |fU - U / (B : ℝ) * fI| + |m / (B : ℝ) * fI| :=
      (abs_sub _ _).trans (by gcongr <;> exact abs_add_le _ _)
    _ ≤ c * (B / (l : ℝ) + 2*w) + 2*c*m := by
      rw [abs_of_nonneg hd.1, abs_of_nonneg hscaled.1]
      change |fU - U / (B : ℝ) * fI| ≤ _ at hinner
      linarith [hd.2, hscaled.2, hinner]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hmissing (show 0 ≤ 2*c by positivity)
      change 2*c*m ≤ _ at hh
      ring_nf at hh ⊢
      linarith

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
