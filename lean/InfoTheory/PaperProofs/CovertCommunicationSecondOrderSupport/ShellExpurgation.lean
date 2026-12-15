import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellOverlap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt

/-! Concentration and deletion for the uniform random binary codebook.
The codebook sample space permits repeated supports. -/

open Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n w M : ℕ}

section Sampling

variable {A : Type*} [Fintype A]

/-- Resampling any single coordinate leaves the uniform random codebook law
unchanged, by swapping the old word with an extra uniform draw. -/
private theorem book_resample (j : Fin M) (f : (Fin M → A) → ℝ) :
    (Fintype.card A : ℝ) * ∑ X, f X = ∑ X : Fin M → A, ∑ a, f (Function.update X j a) := by
  let swap : ((Fin M → A) × A) → ((Fin M → A) × A) :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hi : Function.Involutive swap := by
    rintro ⟨X, a⟩
    simp [swap, Function.update_idem]
  have he := Equiv.sum_comp (hi.toPerm swap) (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [swap, nsmul_eq_mul, mul_sum] using he.symm

private theorem centered_sum_sq [Nonempty A] (g : A → A → ℝ) (hzero : ∀ a, ∑ b, g a b = 0)
    {D : ℝ} (hD : 0 ≤ D) (hsq : ∀ a, ∑ b, g a b ^ 2 ≤ Fintype.card A * D)
    (m : Fin M) :
    ∑ X : Fin M → A, (∑ i ∈ univ.erase m, g (X m) (X i)) ^ 2 ≤
      M * ((Fintype.card (Fin M → A) : ℝ) * D) := by
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hdiag (i : Fin M) (hi : i ≠ m) :
      ∑ X : Fin M → A, g (X m) (X i) ^ 2 ≤ (Fintype.card (Fin M → A) : ℝ) * D := by
    apply le_of_mul_le_mul_left _ hc
    rw [book_resample i]
    simp only [Function.update_of_ne (Ne.symm hi), Function.update_self]
    exact (sum_le_sum (s := univ) (fun X _ => hsq (X m))).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring)
  have hoff (i j : Fin M) (hi : i ≠ m) (hij : i ≠ j) :
      ∑ X : Fin M → A, g (X m) (X i) * g (X m) (X j) = 0 := by
    apply mul_left_cancel₀ hc.ne'
    rw [book_resample i]
    simp only [Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hij),
      Function.update_self, ← sum_mul, hzero, zero_mul, sum_const_zero, mul_zero]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ univ.erase m, (Fintype.card (Fin M → A) : ℝ) * D := by
      apply sum_le_sum
      intro i hi
      have him := (mem_erase.mp hi).1
      rw [sum_comm, sum_eq_single_of_mem i hi]
      · simpa [sq] using hdiag i him
      · intro j _ hji
        simpa only [mul_comm] using hoff i j him (Ne.symm hji)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (univ.erase m).card ≤ M by
        simp)

end Sampling

/-- A uniform binary word as an element of a finite sample space. -/
abbrev ShellWord (n w : ℕ) := ↥(binarySupports n w)

/-- The rival weight B raised to the overlap. -/
def overlapScore (B : ℝ) (S T : ShellWord n w) : ℝ := B ^ (S.val ∩ T.val).card

/-- Uniform expectation of an overlap score given the true word. -/
def overlapMean (B : ℝ) (S : ShellWord n w) : ℝ :=
  (∑ T, overlapScore B S T) / Fintype.card (ShellWord n w)

theorem overlapMean_le (hn : 0 < n) {C B : ℝ} (hw : (w : ℝ) ≤ C * Real.sqrt n)
    (hB : 1 ≤ B) (S : ShellWord n w) :
    overlapMean B S ≤ Real.exp ((B - 1) * C ^ 2) := by
  have hw' : S.val.card = w := (mem_powersetCard.mp S.property).2
  have he : overlapMean B S = shellMean w (fun T => B ^ (S.val ∩ T).card) := by
    unfold overlapMean overlapScore shellMean ShellWord
    rw [Fintype.card_coe]
    exact congrArg (fun x : ℝ => x / (binarySupports n w).card)
      (sum_finset_coe (fun T => B ^ (S.val ∩ T).card) _)
  rw [he]
  refine (shellOverlap_mgf_le hn _ hw' hB).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hB)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  simpa [mul_pow, Real.sq_sqrt] using pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2

/-- In particular the conditional variance is bounded uniformly on square-root
weight shells. -/
theorem overlapScore_variance_le (hn : 0 < n) {C B : ℝ} (hw : (w : ℝ) ≤ C * Real.sqrt n)
    (hB : 1 ≤ B) (S : ShellWord n w) :
    (∑ T, (overlapScore B S T - overlapMean B S) ^ 2) ≤
      Fintype.card (ShellWord n w) * Real.exp ((B ^ 2 - 1) * C ^ 2) := by
  let : Nonempty (ShellWord n w) := ⟨S⟩
  have hc : (0 : ℝ) < Fintype.card (ShellWord n w) := by exact_mod_cast Fintype.card_pos
  have hmean : (∑ T, overlapScore B S T) =
      Fintype.card (ShellWord n w) * overlapMean B S := by
    rw [overlapMean, mul_div_cancel₀ _ hc.ne']
  have he := overlapMean_le hn hw (show 1 ≤ B ^ 2 from one_le_pow₀ hB) S
  rw [overlapMean, div_le_iff₀ hc, mul_comm] at he
  have hsq (T : ShellWord n w) : overlapScore (B ^ 2) S T = (overlapScore B S T) ^ 2 := by
    rw [overlapScore, overlapScore, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [hsq] at he
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, hmean]
  nlinarith [mul_nonneg hc.le (sq_nonneg (overlapMean B S))]

/-- Rival-score sum before deletion. -/
def overlapTotal (B : ℝ) (X : Fin M → ShellWord n w) (m : Fin M) : ℝ :=
  ∑ i ∈ univ.erase m, overlapScore B (X m) (X i)

/-- Messages removed according to the paper's threshold 2 μ M. -/
def overlapBad (B : ℝ) (X : Fin M → ShellWord n w) : Finset (Fin M) :=
  univ.filter (fun m => 2 * overlapMean B (X m) * M < overlapTotal B X m)

private theorem bad_indicator_le {B : ℝ} (hB : 1 ≤ B) (X : Fin M → ShellWord n w)
    (m : Fin M) :
    (if m ∈ overlapBad B X then (M : ℝ) ^ 2 else 0) ≤
      (∑ i ∈ univ.erase m, (overlapScore B (X m) (X i) - overlapMean B (X m))) ^ 2 := by
  split
  · next h =>
      have ht := (mem_filter.mp h).2
      have hpos : 1 ≤ overlapMean B (X m) := by
        let : Nonempty (ShellWord n w) := ⟨X m⟩
        have hc : (0 : ℝ) < Fintype.card (ShellWord n w) := by exact_mod_cast Fintype.card_pos
        rw [overlapMean, le_div_iff₀ hc, one_mul]
        simpa using (sum_le_sum (s := univ) (fun T (_ : T ∈ (univ : Finset (ShellWord n w))) =>
          show (1 : ℝ) ≤ overlapScore B (X m) T from one_le_pow₀ hB))
      have hc : ((univ.erase m).card : ℝ) ≤ M := by
        exact_mod_cast (show (univ.erase m).card ≤ M by simp)
      apply pow_le_pow_left₀ (by positivity)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      unfold overlapTotal at ht
      nlinarith [mul_le_mul_of_nonneg_right hc (zero_le_one.trans hpos),
        mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α := ℝ) M)]
  · exact sq_nonneg _

/-- The expected number of messages flagged for deletion, under the actual
uniform product law on supports, is at most exp((B²-1) C²). -/
theorem overlapBad_sum_le (hn : 0 < n) (hw' : w ≤ n) (hM : 0 < M)
    {C B : ℝ} (hw : (w : ℝ) ≤ C * Real.sqrt n) (hB : 1 ≤ B) :
    (∑ X : Fin M → ShellWord n w, ((overlapBad B X).card : ℝ)) ≤
      Fintype.card (Fin M → ShellWord n w) * Real.exp ((B ^ 2 - 1) * C ^ 2) := by
  let : Nonempty (ShellWord n w) := by
    obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr (show w ≤ (univ : Finset (Fin n)).card by
      simpa using hw')
    exact ⟨⟨S, hs⟩⟩
  let g (S T : ShellWord n w) := overlapScore B S T - overlapMean B S
  have hz (S : ShellWord n w) : ∑ T, g S T = 0 := by
    have hc : (0 : ℝ) < Fintype.card (ShellWord n w) := by exact_mod_cast Fintype.card_pos
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, overlapMean]
    rw [mul_div_cancel₀ _ hc.ne', sub_self]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)
  rw [sum_mul]
  calc
    _ ≤ ∑ X : Fin M → ShellWord n w, ∑ m : Fin M,
          (∑ i ∈ univ.erase m, g (X m) (X i)) ^ 2 := by
      apply sum_le_sum
      intro X _
      have h := sum_le_sum (s := univ) (fun m _ => bad_indicator_le hB X m)
      rw [← sum_filter, sum_const, nsmul_eq_mul] at h
      simpa only [filter_mem_eq_inter, univ_inter] using h
    _ ≤ _ := by
      rw [sum_comm]
      have hs := sum_le_sum (s := univ) (fun (m : Fin M) _ =>
        centered_sum_sq g hz (Real.exp_pos _).le (overlapScore_variance_le hn hw hB) m)
      apply hs.trans_eq
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Probability of deleting more than a 1/√M fraction, in an i.i.d. uniform
codebook including possible repetitions. -/
theorem shellExpurgation_failure_le (hn : 0 < n) (hw' : w ≤ n) (hM : 0 < M)
    {C B : ℝ} (hw : (w : ℝ) ≤ C * Real.sqrt n) (hB : 1 ≤ B) :
    ((univ.filter (fun X : Fin M → ShellWord n w =>
      Real.sqrt M < ((overlapBad B X).card : ℝ))).card : ℝ) /
       Fintype.card (Fin M → ShellWord n w) ≤ Real.exp ((B ^ 2 - 1) * C ^ 2) / Real.sqrt M := by
  let : Nonempty (ShellWord n w) := by
    obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr (show w ≤ (univ : Finset (Fin n)).card by
      simpa using hw')
    exact ⟨⟨S, hs⟩⟩
  have hc : (0 : ℝ) < Fintype.card (Fin M → ShellWord n w) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hc (by positivity), mul_comm (Real.exp _)]
  refine le_trans ?_ (overlapBad_sum_le hn hw' hM hw hB)
  rw [← nsmul_eq_mul, ← sum_const]
  let bad := univ.filter (fun X : Fin M → ShellWord n w =>
      Real.sqrt M < ((overlapBad B X).card : ℝ))
  refine le_trans (b := ∑ X ∈ bad, ((overlapBad B X).card : ℝ)) ?_ ?_
  · exact sum_le_sum (fun X hx => (mem_filter.mp hx).2.le)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ bad) (by intros; positivity)

/-- The retained messages satisfy both the size guarantee and a uniform bound
on the sum over their surviving rivals. -/
theorem shellExpurgation_survivors (hn : 0 < n) {C B : ℝ}
    (hw : (w : ℝ) ≤ C * Real.sqrt n) (hB : 1 ≤ B) (X : Fin M → ShellWord n w)
    (hok : ((overlapBad B X).card : ℝ) ≤ Real.sqrt M) :
    let kept := univ \ overlapBad B X
    (M : ℝ) - Real.sqrt M ≤ kept.card ∧
      ∀ m ∈ kept, ∑ i ∈ kept.erase m, overlapScore B (X m) (X i) ≤
        2 * Real.exp ((B - 1) * C ^ 2) * M := by
  intro kept
  constructor
  · have he : kept.card + (overlapBad B X).card = M := by
      simpa [kept] using card_sdiff_add_card_eq_card (subset_univ (overlapBad B X))
    have he' : (kept.card : ℝ) + (overlapBad B X).card = M := by exact_mod_cast he
    linarith
  · intro m hm
    have ht : overlapTotal B X m ≤ 2 * overlapMean B (X m) * M := by
      have h := (mem_sdiff.mp hm).2
      simpa [overlapBad] using h
    refine le_trans ?_ (ht.trans ?_)
    · apply sum_le_sum_of_subset_of_nonneg (erase_subset_erase m (subset_univ kept))
      intro i _ _
      exact pow_nonneg (zero_le_one.trans hB) _
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (overlapMean_le hn hw hB (X m)) (by norm_num)) (by positivity)

end

run_cmd do
  for result in #[``overlapMean_le, ``overlapScore_variance_le,
      ``overlapBad_sum_le, ``shellExpurgation_failure_le, ``shellExpurgation_survivors] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
