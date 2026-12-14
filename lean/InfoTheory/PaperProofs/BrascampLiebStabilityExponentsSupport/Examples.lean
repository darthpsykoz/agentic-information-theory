import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CommutingConstant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The exact commuting examples and the one-block degenerate case. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

/-- Every nonempty incidence set equals the whole ground set when there is
only one block. Its entropy deficit and total correlation vanish. -/
theorem one_block_deficit_eq_zero {J : Type*} [Fintype J] [DecidableEq J]
    (A : J → BlockSet 1) (c : J → ℝ) (hA : ∀ j, (A j).Nonempty)
    (hbal : ∑ j ∈ incident A 0, c j = 1) (h : BlockSet 1 → ℝ) :
    blockDeficit A c h = 0 ∧ blockTotalCorrelation h = 0 := by
  have hAll (j : J) : A j = univ := by
    obtain ⟨i, hi⟩ := hA j
    apply Finset.eq_univ_of_forall
    intro k
    rw [Fin.eq_zero k, ← Fin.eq_zero i]
    exact hi
  have hc : ∑ j, c j = 1 := by simpa [incident, hAll] using hbal
  have hsingle : ({(0 : Fin 1)} : BlockSet 1) = univ := by
    ext j
    simp [Fin.eq_zero j]
  constructor
  · simp [blockDeficit, hAll, ← Finset.sum_mul, hc]
  · unfold blockTotalCorrelation
    rw [Fin.sum_univ_one, hsingle, sub_self]

variable {r : ℕ}

private def loomisIncidence (i : Fin r) : BlockSet r := univ.erase i

private noncomputable def loomisWeight (_ : Fin r) : ℝ := 1 / ((r : ℝ) - 1)

private theorem loomis_hit {S : BlockSet r} (hS : 2 ≤ S.card) (j : Fin r) :
    hit S (loomisIncidence j) = 1 := by
  unfold hit
  apply ite_eq_left
  by_contra h
  have hsub : S ⊆ {j} := by
    intro i hi
    have he : i = j := by
      by_contra hne
      exact h ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_erase.mpr ⟨hne, mem_univ _⟩⟩⟩
    simpa using he
  have hcard := Finset.card_le_card hsub
  simp at hcard
  omega

theorem loomisWhitney_subset_ratio (hr : 2 ≤ r) {S : BlockSet r} (hS : 2 ≤ S.card) :
    coverageRatio loomisIncidence loomisWeight S = ((S.card : ℝ) - 1) * ((r : ℝ) - 1) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr₀ : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hr'.ne'
  have hw : touchingWeight loomisIncidence loomisWeight S - 1 = 1 / ((r : ℝ) - 1) := by
    simp [touchingWeight, loomis_hit hS, loomisWeight]
    field_simp
    ring
  unfold coverageRatio
  rw [hw]
  field_simp

/-- Example 2(1). Loomis–Whitney has the exact value `K_* = (r-1)^2`. -/
theorem commutingConstant_loomisWhitney (hr : 2 ≤ r) :
    commutingConstant loomisIncidence loomisWeight hr = ((r : ℝ) - 1) ^ 2 := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hU : 2 ≤ (univ : BlockSet r).card := by simpa using hr
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, he⟩ := commutingConstant_attained loomisIncidence loomisWeight hr
    rw [← he, loomisWhitney_subset_ratio hr hS, pow_two]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have hc : (S.card : ℝ) ≤ r := by exact_mod_cast (show S.card ≤ r by
      simpa using Finset.card_le_univ S)
    linarith
  · have he := le_commutingConstant loomisIncidence loomisWeight hr hU
    simpa [loomisWhitney_subset_ratio hr hU, pow_two] using he

private def properIncidence : Fin 4 → BlockSet 4 := ![{0, 1}, {0, 2}, {1, 2}, {3}]
private def properWeight : Fin 4 → ℚ := ![1/2, 1/2, 1/2, 1]

private def properRatio (S : BlockSet 4) : ℚ :=
  ((S.card : ℚ) - 1) /
    ((∑ j, properWeight j * (if (S ∩ properIncidence j).Nonempty then 1 else 0)) - 1)

private theorem properRatio_eq (S : BlockSet 4) :
    (properRatio S : ℝ) = coverageRatio properIncidence (fun j => (properWeight j : ℝ)) S := by
  unfold properRatio coverageRatio touchingWeight hit
  push_cast
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> norm_num

private theorem properRatio_certificate :
    ∀ S : BlockSet 4, 2 ≤ S.card → properRatio S ≤ 4 ∧
      (properRatio S = 4 ↔ S = ({0, 1, 2} : BlockSet 4)) := by
  decide +kernel

private def properExpectedRatio (S : BlockSet 4) : ℚ :=
  if S = {0, 1, 2} then 4
  else if S = univ ∨ (S.card = 2 ∧ 3 ∉ S) then 2
  else if S.card = 2 then 1
  else 4 / 3

private theorem properRatio_all_cases :
    ∀ S : BlockSet 4, 2 ≤ S.card → properRatio S = properExpectedRatio S := by
  decide +kernel

/-- The four-block datum is balanced, has distinct incidence patterns, and
has the five exact ratios grouped by subset in Example 2(2). -/
theorem strictProperSubset_data_and_ratios :
    let c (j : Fin 4) : ℝ := properWeight j
    (∀ i, ∑ j ∈ incident properIncidence i, c j = 1) ∧
    Function.Injective (incident properIncidence) ∧
    ∀ S : BlockSet 4, 2 ≤ S.card →
      coverageRatio properIncidence c S =
        if S = {0, 1, 2} then 4
        else if S = univ ∨ (S.card = 2 ∧ 3 ∉ S) then 2
        else if S.card = 2 then 1
        else 4 / 3 := by
  intro c
  have hbal : ∀ i, ∑ j ∈ incident properIncidence i, properWeight j = (1 : ℚ) := by
    decide +kernel
  have hinj : ∀ i j : Fin 4, incident properIncidence i = incident properIncidence j → i = j := by
    decide +kernel
  refine ⟨?_, fun {i j} h => hinj i j h, ?_⟩
  · intro i
    change ∑ j ∈ incident properIncidence i, (properWeight j : ℝ) = 1
    exact_mod_cast hbal i
  · intro S hS
    rw [← properRatio_eq, properRatio_all_cases S hS]
    unfold properExpectedRatio
    split <;> try norm_num
    split <;> try norm_num
    split <;> norm_num

/-- Example 2(2), with block labels shifted down by one as `Fin 4` indices.
The unique maximizing subset omits block four, and its ratio is four. -/
theorem commutingConstant_strictProperSubset :
    let c (j : Fin 4) : ℝ := properWeight j
    commutingConstant properIncidence c (by decide) = 4 ∧
      ∀ S : BlockSet 4, 2 ≤ S.card →
        (coverageRatio properIncidence c S = 4 ↔ S = ({0, 1, 2} : BlockSet 4)) := by
  intro c
  have hEq (S : BlockSet 4) (hS : 2 ≤ S.card) :
      coverageRatio properIncidence c S = 4 ↔ S = ({0, 1, 2} : BlockSet 4) := by
    rw [← properRatio_eq]
    norm_cast
    exact (properRatio_certificate S hS).2
  refine ⟨le_antisymm ?_ ?_, hEq⟩
  · obtain ⟨S, hS, hmax⟩ := commutingConstant_attained properIncidence c (by decide)
    rw [← hmax, ← properRatio_eq]
    exact_mod_cast (properRatio_certificate S hS).1
  · let S : BlockSet 4 := {0, 1, 2}
    have hS : 2 ≤ S.card := by decide
    rw [← (hEq S hS).mpr rfl]
    exact le_commutingConstant _ _ (by decide) hS

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
