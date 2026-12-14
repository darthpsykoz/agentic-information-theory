import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite sliding-window estimates for adversarial deletions. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Zero mass in a window of length `width` starting at `start`. -/
def windowZeroCount (g : ℕ → ℝ) (start width : ℕ) : ℝ :=
  ∑ i ∈ Finset.range width, g (start + i)

/-- Sliding deficit with starts measured from the left endpoint of the interval.
Each full window contributes the positive part of its mean shortage. -/
noncomputable def slidingDeficit (g : ℕ → ℝ) (length : ℕ) (c : ℝ) (width : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (length + 1 - width), max (c - windowZeroCount g x width / width) 0

/-- Moving the factor `1 / width` out of each summand recovers the
manuscript's definition of `F_{c,v}`. -/
theorem slidingDeficit_eq_total (g : ℕ → ℝ) (length : ℕ) (c : ℝ) {width : ℕ}
    (hw : 0 < width) :
    slidingDeficit g length c width =
      (∑ x ∈ Finset.range (length + 1 - width),
        max (c * width - windowZeroCount g x width) 0) / width := by
  have hwidth : 0 < (width : ℝ) := by exact_mod_cast hw
  unfold slidingDeficit
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← max_div_div_right hwidth.le, zero_div]
  congr 1
  field_simp

private theorem sum_windowZeroCount_le (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {starts offset width length : ℕ}
    (h : ∀ x < starts, ∀ i < width, x + offset + i < length) :
    (∑ x ∈ Finset.range starts, windowZeroCount g (x + offset) width) ≤
      width * windowZeroCount g 0 length := by
  unfold windowZeroCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range width, ∑ i ∈ Finset.range length, g (0 + i) := by
      apply Finset.sum_le_sum
      intro i hi
      let e : ℕ ↪ ℕ := addRightEmbedding (offset + i)
      rw [show (∑ x ∈ Finset.range starts, g (x + offset + i)) =
        ∑ x ∈ (Finset.range starts).map e, g x by simp [e, add_assoc]]
      simp only [zero_add]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        have hy' := h y (Finset.mem_range.mp hy) i (Finset.mem_range.mp hi)
        exact Finset.mem_range.mpr (by simpa [e, add_assoc] using hy')
      · exact fun x _ _ => hg x
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem windowZeroCount_split (g : ℕ → ℝ) (x : ℕ) {w v : ℕ} (hwv : w ≤ v) :
    windowZeroCount g x v =
      windowZeroCount g x w + windowZeroCount g (x + w) (v - w) := by
  unfold windowZeroCount
  conv_lhs => rw [← Nat.add_sub_of_le hwv, Finset.sum_range_add]
  simp only [add_assoc, add_comm w]

private theorem slidingDeficit_lipschitz (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (length : ℕ) {c : ℝ} (hc : 0 ≤ c) {w v : ℕ} (hw : 0 < w) (hwv : w ≤ v) :
    |slidingDeficit g length c v - slidingDeficit g length c w| ≤
      c * (v - (w : ℝ)) + (2 * (v - (w : ℝ)) / v) * windowZeroCount g 0 length := by
  let starts := length + 1 - v
  let extra := (length + 1 - w) - starts
  let term (x u : ℕ) := max (c - windowZeroCount g x u / u) 0
  have hwp : 0 < (w : ℝ) := by exact_mod_cast hw
  have hvp : 0 < (v : ℝ) := by exact_mod_cast hw.trans_le hwv
  have hwv' : (w : ℝ) ≤ v := by exact_mod_cast hwv
  have hzero (x u : ℕ) : 0 ≤ windowZeroCount g x u :=
    Finset.sum_nonneg (fun i _ => hg (x + i))
  have hcount : length + 1 - w = starts + extra := by dsimp [starts, extra]; omega
  have hextra : extra ≤ v - w := by dsimp [starts, extra]; omega
  have hwstarts (x : ℕ) (hx : x < starts) : x + v ≤ length := by dsimp [starts] at hx; omega
  let short := ∑ x ∈ Finset.range starts, windowZeroCount g x w
  let tail := ∑ x ∈ Finset.range starts, windowZeroCount g (x + w) (v - w)
  have hshort : short ≤ w * windowZeroCount g 0 length := by
    simpa [short] using sum_windowZeroCount_le g hg (starts := starts) (offset := 0)
      (width := w) (length := length)
      (fun x hx i hi => by have := hwstarts x hx; omega)
  have htail : tail ≤ (↑(v - w) : ℝ) * windowZeroCount g 0 length :=
    sum_windowZeroCount_le g hg (fun x hx i hi => by have := hwstarts x hx; omega)
  have hcoeff : 0 ≤ (v - (w : ℝ)) / (v * w) := by positivity
  have hterm (x : ℕ) :
      |term x v - term x w| ≤ windowZeroCount g (x + w) (v - w) / v +
        (v - (w : ℝ)) / (v * w) * windowZeroCount g x w := calc
    _ ≤ |(c - windowZeroCount g x v / v) - (c - windowZeroCount g x w / w)| :=
      abs_max_sub_max_le_abs _ _ _
    _ = |(v - (w : ℝ)) / (v * w) * windowZeroCount g x w -
        windowZeroCount g (x + w) (v - w) / v| := by
      congr 1
      rw [windowZeroCount_split g x hwv]
      field_simp
      ring
    _ ≤ _ := by
      have h := abs_sub ((v - (w : ℝ)) / (v * w) * windowZeroCount g x w)
        (windowZeroCount g (x + w) (v - w) / v)
      rw [abs_of_nonneg (mul_nonneg hcoeff (hzero x w)),
        abs_of_nonneg (div_nonneg (hzero (x + w) (v - w)) hvp.le)] at h
      exact h.trans_eq (add_comm _ _)
  have hcommon :
      |(∑ x ∈ Finset.range starts, term x v) - ∑ x ∈ Finset.range starts, term x w| ≤
        (2 * (v - (w : ℝ)) / v) * windowZeroCount g 0 length := calc
    _ ≤ ∑ x ∈ Finset.range starts, |term x v - term x w| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.range starts, (windowZeroCount g (x + w) (v - w) / v +
        (v - (w : ℝ)) / (v * w) * windowZeroCount g x w) :=
      Finset.sum_le_sum (fun x _ => hterm x)
    _ = tail / v + (v - (w : ℝ)) / (v * w) * short := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ (↑(v - w) : ℝ) * windowZeroCount g 0 length / v +
        (v - (w : ℝ)) / (v * w) * (w * windowZeroCount g 0 length) :=
      add_le_add (div_le_div_of_nonneg_right htail hvp.le)
        (mul_le_mul_of_nonneg_left hshort hcoeff)
    _ = _ := by rw [Nat.cast_sub hwv]; field_simp; ring
  let leftover := ∑ x ∈ Finset.range extra, term (starts + x) w
  have hleft_nonneg : 0 ≤ leftover := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hleft : leftover ≤ c * (v - (w : ℝ)) := calc
    _ ≤ ∑ _ ∈ Finset.range extra, c := Finset.sum_le_sum (fun x _ =>
      max_le (sub_le_self c (div_nonneg (hzero _ _) hwp.le)) hc)
    _ = c * (extra : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      rw [← Nat.cast_sub hwv]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hextra) hc
  change |(∑ x ∈ Finset.range starts, term x v) -
    ∑ x ∈ Finset.range (length + 1 - w), term x w| ≤ _
  rw [hcount, Finset.sum_range_add, ← sub_sub]
  calc
    _ ≤ |(∑ x ∈ Finset.range starts, term x v) - ∑ x ∈ Finset.range starts, term x w| +
        |leftover| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hleft_nonneg]; linarith

/-- The manuscript's Lipschitz estimate for any integer interval `[left, right)`
and nonnegative integral gap counts. The right endpoint may equal the left. -/
theorem integerIntervalDeficitLipschitz (g : ℤ → ℕ) {left right : ℤ} (_h : left ≤ right)
    {c : ℝ} (hc : 0 < c) {w v : ℕ} (hw : 1 ≤ w) (hwv : w ≤ v) :
    let gaps (i : ℕ) : ℝ := g (left + (i : ℤ))
    let length := (right - left).toNat
    |slidingDeficit gaps length c v - slidingDeficit gaps length c w| ≤
      c * (v - (w : ℝ)) + (2 * (v - (w : ℝ)) / v) * windowZeroCount gaps 0 length :=
  slidingDeficit_lipschitz _ (fun _ => Nat.cast_nonneg _) _ hc.le hw hwv

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
