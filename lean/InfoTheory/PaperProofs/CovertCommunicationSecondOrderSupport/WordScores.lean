import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreIntervals
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExpurgation

/-! Change of measure for two competing words, allowing zeros in the active row. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y : Type*} [Fintype Y] {n w : ℕ}

noncomputable def wordMass (B : DMC Bool Y) (S : Finset (Fin n)) (z : Fin n → Y) :=
  (B.power n).trans (fun i => decide (i ∈ S)) z

noncomputable def wordScore (B : DMC Bool Y) (S : Finset (Fin n)) (z : Fin n → Y) :=
  ∑ i ∈ S, activeScore B (z i)

private theorem active_positive (B : DMC Bool Y) (S : Finset (Fin n)) (z : Fin n → Y)
    (hp : 0 < wordMass B S z) (i : Fin n) (hi : i ∈ S) : 0 < B.trans true (z i) := by
  refine (B.nonneg _ _).lt_of_ne fun he => hp.ne' ?_
  change (∏ j, B.trans (decide (j ∈ S)) (z j)) = 0
  exact prod_eq_zero (mem_univ i) (by simpa [hi] using he.symm)

private theorem mass_formula (B : DMC Bool Y) (hb : ∀ y, 0 < B.trans false y)
    (S : Finset (Fin n)) (z : Fin n → Y) (hp : ∀ i ∈ S, 0 < B.trans true (z i)) :
    wordMass B S z = exp (wordScore B S z) * ∏ i, B.trans false (z i) := by
  unfold wordScore
  rw [exp_sum, ← prod_ite_mem_eq, ← prod_mul_distrib]
  change (∏ i, B.trans (decide (i ∈ S)) (z i)) = _
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi,activeScore,exp_log (div_pos (hp i hi) (hb _)),(hb (z i)).ne']
  · simp [hi]

theorem rival_scores (B : DMC Bool Y) (hb : ∀ y, 0 < B.trans false y)
    (S T : Finset (Fin n)) (z : Fin n → Y)
    (hp : 0 < wordMass B S z) (hle : wordMass B S z ≤ wordMass B T z)
    {γ J : ℝ} (ht : γ ≤ wordScore B S z) (hJ : ∀ y, activeScore B y ≤ J) :
    γ - (S ∩ T).card * J ≤ wordScore B (S \ T) z ∧
    wordScore B (S \ T) z ≤ wordScore B (T \ S) z ∧
    wordMass B S z = wordMass B (S ∪ T) z * exp (-wordScore B (T \ S) z) := by
  have hs := active_positive B S z hp
  have hr := active_positive B T z (hp.trans_le hle)
  have hu : ∀ i ∈ S ∪ T, 0 < B.trans true (z i) := fun i hi =>
    (mem_union.mp hi).elim (hs i) (hr i)
  have hscore : wordScore B S z ≤ wordScore B T z := by
    rw [mass_formula B hb S z hs, mass_formula B hb T z hr] at hle
    exact exp_le_exp.mp (le_of_mul_le_mul_right hle (prod_pos fun _ _ => hb _))
  have h1 : wordScore B (S \ T) z + wordScore B (S ∩ T) z = wordScore B S z := by
    unfold wordScore
    rw [← sdiff_inter_self_left S T, sum_sdiff inter_subset_left]
  have h2 : wordScore B (T \ S) z + wordScore B (S ∩ T) z = wordScore B T z := by
    unfold wordScore
    rw [← sdiff_inter_self_right T S, sum_sdiff inter_subset_right]
  have h3 : wordScore B (S ∪ T) z = wordScore B S z + wordScore B (T \ S) z := by
    unfold wordScore
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
  have h4 : wordScore B (S ∩ T) z ≤ (S ∩ T).card * J := by
    simpa [wordScore] using (sum_le_sum (s := S ∩ T) (fun i _ => hJ (z i)))
  refine ⟨by linarith, by linarith, ?_⟩
  rw [mass_formula B hb S z hs, mass_formula B hb (S ∪ T) z hu, h3, mul_right_comm,
    ← exp_add, add_neg_cancel_right]

private theorem true_score_mean (B : DMC Bool Y) :
    finiteMean (dmcRow B true) (activeScore B) =
      klNats (dmcRow B true) (dmcRow B false) := by
  rw [klNats_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  change B.trans true y * Real.log (B.trans true y / B.trans false y) =
    if B.trans true y ≤ 0 then 0 else _
  split
  · rename_i h
    rw [le_antisymm h (B.nonneg _ _), zero_mul]
  · rfl


theorem zero_score_mass (B : DMC Bool Y) (hV : binaryVariance B = 0)
    (S : Finset (Fin n)) (hs : S.card = w) :
    (∑ z, if wordScore B S z < klNats (dmcRow B true) (dmcRow B false) * w
      then wordMass B S z else 0) = 0 := by
  have hL (y : Y) (hy : 0 < B.trans true y) :
      activeScore B y = klNats (dmcRow B true) (dmcRow B false) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun z => B.trans true z *
        (activeScore B z - finiteMean (dmcRow B true) (activeScore B))^2)
      (fun z _ => mul_nonneg (B.nonneg _ _) (sq_nonneg _))).mp hV y (Finset.mem_univ _)
    rw [true_score_mean] at hz
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hy.ne')))
  apply sum_eq_zero
  intro z _
  rcases (show 0 ≤ wordMass B S z from (B.power n).nonneg _ _).eq_or_lt with h|h
  · simp [← h]
  have heq : wordScore B S z = klNats (dmcRow B true) (dmcRow B false) * w := by
    unfold wordScore
    rw [sum_congr rfl (g := fun _ => klNats (dmcRow B true) (dmcRow B false)) fun i hi =>
      hL _ (active_positive B S z h i hi), sum_const, hs, nsmul_eq_mul, mul_comm]
  exact ite_eq_right (not_lt.mpr heq.ge)


run_cmd do
  for result in #[``rival_scores, ``zero_score_mass] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
