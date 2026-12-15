import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform constant-weight rivals in the proof of binary reliability, part (2).
A binary word is represented by the set of its active coordinates. -/

open Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n w j : ℕ}

/-- All supports of binary words of length `n` and weight `w`. -/
def binarySupports (n w : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard w

/-- Uniform average over the rival's active coordinates. -/
def shellMean (w : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ T ∈ binarySupports n w, f T) / (binarySupports n w).card

theorem binarySupports_card (n w : ℕ) : (binarySupports n w).card = n.choose w := by
  simp [binarySupports]

private theorem overlap_count (S : Finset (Fin n)) (hw : S.card = w) (hj : j ≤ w) :
    (∑ T ∈ binarySupports n w, (S ∩ T).card.choose j) =
      w.choose j * (n - j).choose (w - j) := by
  calc
    _ = ∑ T ∈ binarySupports n w, ∑ U ∈ S.powersetCard j, if U ⊆ T then 1 else 0 := by
      apply sum_congr rfl
      intro T _
      have he : (S ∩ T).powersetCard j = (S.powersetCard j).filter (· ⊆ T) := by
        ext U
        simp only [mem_powersetCard, mem_filter, subset_inter_iff]
        exact and_right_comm
      rw [← card_powersetCard, he, ← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      have hU (U : Finset (Fin n)) (hu : U ∈ S.powersetCard j) :
          (∑ T ∈ binarySupports n w, if U ⊆ T then 1 else 0) = (n - j).choose (w - j) := by
        have hcard := (mem_powersetCard.mp hu).2
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one, binarySupports,
          card_filter_powersetCard_subset U _ w (subset_univ _) (hcard ▸ hj : U.card ≤ w)]
        simp [hcard]
      rw [sum_congr rfl hU, sum_const, smul_eq_mul, card_powersetCard, hw]

/-- Hypergeometric binomial moments for a fixed support against a uniform rival. -/
theorem shellOverlap_moment (S : Finset (Fin n)) (hw : S.card = w) (hj : j ≤ w) :
    shellMean w (fun T => ((S ∩ T).card.choose j : ℝ)) =
      (w.choose j : ℝ) * (w.descFactorial j : ℝ) / n.descFactorial j := by
  have hwn : w ≤ n := by simpa [hw] using card_le_univ S
  have h1 : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hwn
  have h2 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hwn)
  have h3 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have he : (n.choose w : ℝ) * w.choose j = (n.choose j : ℝ) * (n - j).choose (w - j) :=
    by exact_mod_cast Nat.choose_mul (n := n) hj
  rw [shellMean, binarySupports_card, ← Nat.cast_sum, overlap_count S hw hj,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp
  nlinarith [congrArg (fun x : ℝ => (w.choose j : ℝ) * x) he]

private theorem falling_ratio (hn : 0 < n) (hw : w ≤ n) (hj : j ≤ w) :
    (w.descFactorial j : ℝ) / n.descFactorial j ≤ ((w : ℝ) / n) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjw : j < w := hj
    have hjn : j < n := hjw.trans_le hw
    have h : ((w - j : ℕ) : ℝ) / (n - j : ℕ) ≤ (w : ℝ) / n := by
      rw [Nat.cast_sub hjw.le, Nat.cast_sub hjn.le]
      have hnj : (j : ℝ) < n := by exact_mod_cast hjn
      have hwn : (w : ℝ) ≤ n := by exact_mod_cast hw
      rw [div_le_div_iff₀ (sub_pos.mpr hnj) (by positivity)]
      nlinarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    exact mul_le_mul h (ih hjw.le) (by positivity) (by positivity)

/-- The factorial bound used termwise in the overlap generating function. -/
theorem shellOverlap_moment_le (hn : 0 < n) (S : Finset (Fin n)) (hw : S.card = w)
    (hj : j ≤ w) :
    shellMean w (fun T => ((S ∩ T).card.choose j : ℝ)) ≤
      ((w : ℝ) ^ 2 / n) ^ j / j.factorial := by
  have hwn : w ≤ n := by simpa [hw] using card_le_univ S
  rw [shellOverlap_moment S hw hj, mul_div_assoc]
  refine (mul_le_mul (Nat.choose_le_pow_div (α := ℝ) j w) (falling_ratio hn hwn hj)
    (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow, div_pow, sq, mul_pow]
  ring

private theorem overlap_expand (k w : ℕ) (h : k ≤ w) (t : ℝ) :
    t ^ k = ∑ j ∈ range (w + 1), (t - 1) ^ j * (k.choose j : ℝ) := by
  calc
    _ = (t - 1 + 1) ^ k := by rw [sub_add_cancel]
    _ = ∑ j ∈ range (k + 1), (t - 1) ^ j * (k.choose j : ℝ) := by simp only [add_pow, one_pow, mul_one]
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ h))
      intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (show k < j by simp only [mem_range] at hj; omega)]

/-- Exact generating function, including at t = 1. -/
theorem shellOverlap_mgf_eq (S : Finset (Fin n)) (hw : S.card = w) (t : ℝ) :
    shellMean w (fun T => t ^ (S ∩ T).card) =
      ∑ j ∈ range (w + 1), (t - 1) ^ j *
        ((w.choose j : ℝ) * (w.descFactorial j : ℝ) / n.descFactorial j) := by
  calc
    _ = ∑ j ∈ range (w + 1), (t - 1) ^ j *
          shellMean w (fun T => ((S ∩ T).card.choose j : ℝ)) := by
      unfold shellMean
      simp_rw [fun T : Finset (Fin n) =>
        overlap_expand _ w ((card_le_card (inter_subset_left (s₁ := S) (s₂ := T))).trans_eq hw) t]
      rw [sum_comm]
      simp_rw [div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [shellOverlap_moment S hw (Nat.le_of_lt_succ (mem_range.mp hj))]

/-- Equation (overlap-mgf) for every block length and weight, without an
asymptotic sparsity assumption. -/
theorem shellOverlap_mgf_le (hn : 0 < n) (S : Finset (Fin n)) (hw : S.card = w)
    {t : ℝ} (ht : 1 ≤ t) :
    shellMean w (fun T => t ^ (S ∩ T).card) ≤ Real.exp ((t - 1) * ((w : ℝ) ^ 2 / n)) := by
  have ht' := sub_nonneg.mpr ht
  rw [shellOverlap_mgf_eq S hw t]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) (w + 1))
  apply sum_le_sum
  intro j hj
  have h := shellOverlap_moment_le hn S hw (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [shellOverlap_moment S hw (Nat.le_of_lt_succ (mem_range.mp hj))] at h
  rw [mul_pow, mul_div_assoc ((t - 1) ^ j)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end

run_cmd do
  for result in #[``binarySupports_card, ``shellOverlap_moment, ``shellOverlap_moment_le,
      ``shellOverlap_mgf_eq, ``shellOverlap_mgf_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
