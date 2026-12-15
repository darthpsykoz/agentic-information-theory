import InfoTheory.Core.Channels
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExpurgation
import Mathlib.Data.Finset.Max

/-! From pairwise bounds on the actual channel to maximal error after
expurgation of a uniform random binary constant-weight codebook. -/

open Finset InfoTheory

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Y : Type*} [Fintype Y] {n w M : ℕ} {ε s r b C : ℝ}

/-- Bob's likelihood under a support S. Zero-mass outputs are permitted. -/
def shellMLLaw (B : DMC Bool Y) (S : ShellWord n w) (z : Fin n → Y) : ℝ :=
  (B.power n).trans (fun i => decide (i ∈ S.val)) z

/-- A nonempty restriction of the codebook of the required size admits a
deterministic maximum-likelihood decoder with conditional error at most ε
for every retained message. The decoder outputs the retained index itself. -/
def MLGood (B : DMC Bool Y) (ε : ℝ) (X : Fin M → ShellWord n w) : Prop :=
  ∃ K : Finset (Fin M), K.Nonempty ∧ (M : ℝ) - Real.sqrt M ≤ K.card ∧
    ∃ d : (Fin n → Y) → ↥K,
      (∀ z (m : ↥K), shellMLLaw B (X m.val) z ≤ shellMLLaw B (X (d z).val) z) ∧
      ∀ m : ↥K, (∑ z, if d z ≠ m then shellMLLaw B (X m.val) z else 0) ≤ ε

/-- Exact failure probability when the M supports are independent uniform draws. -/
def shellMLFailure (B : DMC Bool Y) (ε : ℝ) (n w M : ℕ) : ℝ := by
  classical
  exact ((univ.filter (fun X : Fin M → ShellWord n w => ¬ MLGood B ε X)).card : ℝ) /
    Fintype.card (Fin M → ShellWord n w)

section Bounds

variable (B : DMC Bool Y) (miss : ShellWord n w → (Fin n → Y) → Prop)
    [∀ S z, Decidable (miss S z)]
    (hmiss : ∀ S, (∑ z, if miss S z then shellMLLaw B S z else 0) ≤ ε - s)
    (hpair : ∀ S T, (∑ z, if ¬ miss S z ∧ shellMLLaw B S z ≤ shellMLLaw B T z
      then shellMLLaw B S z else 0) ≤ r * overlapScore b S T)

include hmiss hpair in
/-- The union bound counts ties against the true message. It therefore
applies to every deterministic choice among the likelihood maximizers. -/
theorem shellML_error_le (X : Fin M → ShellWord n w) (K : Finset (Fin M))
    (d : (Fin n → Y) → ↥K)
    (hdec : ∀ z (m : ↥K), shellMLLaw B (X m.val) z ≤ shellMLLaw B (X (d z).val) z)
    (m : ↥K) :
    (∑ z, if d z ≠ m then shellMLLaw B (X m.val) z else 0) ≤
      ε - s + r * ∑ i ∈ K.erase m.val, overlapScore b (X m.val) (X i) := by
  let P := shellMLLaw B (X m.val)
  let A (z : Fin n → Y) := if miss (X m.val) z then P z else 0
  let R (i : Fin M) (z : Fin n → Y) :=
    if ¬ miss (X m.val) z ∧ P z ≤ shellMLLaw B (X i) z then P z else 0
  have hp (z : Fin n → Y) : 0 ≤ P z := (B.power n).nonneg _ _
  have hr (z : Fin n → Y) (i : Fin M) : 0 ≤ R i z := by
    unfold R
    split <;> first | exact hp z | exact le_rfl
  calc
    _ ≤ ∑ z, (A z + ∑ i ∈ K.erase m.val, R i z) := by
      apply sum_le_sum
      intro z _
      have hrs := sum_nonneg (s := K.erase m.val) (fun i _ => hr z i)
      by_cases herr : d z ≠ m
      · rw [ite_eq_left herr]
        by_cases hm : miss (X m.val) z
        · unfold A
          rw [ite_eq_left hm]
          exact le_add_of_nonneg_right hrs
        · have hd : (d z).val ∈ K.erase m.val :=
            mem_erase.mpr ⟨fun e => herr (Subtype.ext e), (d z).property⟩
          have ht := single_le_sum (f := fun i => R i z) (fun i _ => hr z i) hd
          have he : R (d z).val z = P z := ite_eq_left ⟨hm, hdec z m⟩
          rw [he] at ht
          unfold A
          rw [ite_eq_right hm, zero_add]
          exact ht
      · rw [ite_eq_right herr]
        exact add_nonneg (by unfold A; split <;> first | exact hp z | exact le_rfl) hrs
    _ ≤ _ := by
      rw [sum_add_distrib, sum_comm (s := univ) (t := K.erase m.val), mul_sum]
      exact add_le_add (hmiss (X m.val)) (sum_le_sum (fun i _ => hpair (X m.val) (X i)))

include hmiss hpair in
/-- Realization of a reliable ML code on every book passing the deletion test. -/
theorem shellML_good (hn : 0 < n) (hM : 2 ≤ M) (hs : (w : ℝ) ≤ C * Real.sqrt n)
    (hb : 1 ≤ b) (hr : 0 ≤ r) (hbudget : r * (2 * Real.exp ((b - 1) * C ^ 2) * M) ≤ s)
    (X : Fin M → ShellWord n w) (hok : ((overlapBad b X).card : ℝ) ≤ Real.sqrt M) :
    MLGood B ε X := by
  let K := univ \ overlapBad b X
  obtain ⟨hsize, hsum⟩ := shellExpurgation_survivors hn hs hb X hok
  have hK : K.Nonempty := by
    have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M from hM)
    have hroot : Real.sqrt M < M := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg M)]
    have hc : (0 : ℝ) < K.card := (sub_pos.mpr hroot).trans_le hsize
    exact card_pos.mp (by exact_mod_cast hc)
  have hmax (z : Fin n → Y) :
      ∃ j : ↥K, ∀ m : ↥K, shellMLLaw B (X m.val) z ≤ shellMLLaw B (X j.val) z := by
    obtain ⟨j, hj, he⟩ := K.exists_max_image (fun i => shellMLLaw B (X i) z) hK
    exact ⟨⟨j, hj⟩, fun m => he m.val m.property⟩
  choose d hd using hmax
  refine ⟨K, hK, hsize, d, hd, ?_⟩
  intro m
  refine (shellML_error_le B miss hmiss hpair X K d hd m).trans ?_
  have h := (mul_le_mul_of_nonneg_left (hsum m.val m.property) hr).trans hbudget
  exact (add_le_add_right h (ε - s)).trans_eq (sub_add_cancel _ _)

include hmiss hpair in
/-- Finite random-code ML achievability from a single-word miss estimate and
a pairwise rival estimate. This includes codebooks drawn with replacement. -/
theorem shellML_failure_le (hn : 0 < n) (hw : w ≤ n) (hM : 2 ≤ M)
    (hs : (w : ℝ) ≤ C * Real.sqrt n) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (hbudget : r * (2 * Real.exp ((b - 1) * C ^ 2) * M) ≤ s) :
    shellMLFailure B ε n w M ≤ Real.exp ((b ^ 2 - 1) * C ^ 2) / Real.sqrt M := by
  classical
  refine le_trans ?_ (shellExpurgation_failure_le hn hw (show 0 < M by omega) hs hb)
  unfold shellMLFailure
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro X hX
  refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge ?_⟩
  intro hok
  exact (mem_filter.mp hX).2
    (shellML_good B miss hmiss hpair hn hM hs hb hr hbudget X hok)

end Bounds
end

run_cmd do
  for result in #[``shellMLLaw, ``MLGood, ``shellMLFailure, ``shellML_error_le,
      ``shellML_good, ``shellML_failure_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
