import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignatureCount
import Mathlib.Combinatorics.Pigeonhole

/-! The finite pair-signature class selected in the proof of Theorem 2. -/

open Filter
open scoped BigOperators Topology Classical

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem pairSignatureBudget_eventually (l : ℕ) (hl : 0 < l) :
    ∀ᶠ n : ℕ in atTop,
      (l : ℝ) * (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 2)) ≤
        (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 3)) := by
  let A := pairSignatureSlotExponent l + 2
  have ht : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht) (max 1 (Real.logb 2 l + 1))] with n hn
  let L := Real.logb 2 n
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hn
  have hL₂ : Real.logb 2 l + 1 ≤ L := (le_max_right _ _).trans hn
  have hterm : Real.logb 2 l ≤ L^A*(L-1) := calc
    _ ≤ L-1 := by linarith
    _ ≤ L^A*(L-1) := le_mul_of_one_le_left (sub_nonneg.mpr hL₁) (one_le_pow₀ hL₁)
  have h₁ : (l : ℝ) = (2 : ℝ)^Real.logb 2 l :=
    (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hl)).symm
  change (l : ℝ) * (2 : ℝ)^(L^A) ≤ (2 : ℝ)^(L^(A+1))
  rw [h₁, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [pow_succ L A]
  linarith

/-- Every sufficiently long binary family above the paper's quasipolynomial size
threshold has a pair-signature class with at least `l` words, provided its block records
obey the verified depth-count hypothesis. -/
theorem exists_pairSignatureClass_eventually (l : ℕ) (hl : 2 ≤ l) (p : Fin l → ℕ) (χ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Finset (List Bool)) (sg : List Bool → PairSignatureRecords n p),
      (∀ x ∈ C, ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2*n ∧ (sg x).2.length ≤ pairSignatureDepthSlots l P χ) →
      (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 3)) < (C.card : ℝ) →
      ∃ r ∈ C.image sg, l ≤ (C.filter fun x => sg x = r).card := by
  classical
  filter_upwards [pairSignatureRecordsCount_eventually l p χ, pairSignatureBudget_eventually l (by omega)] with n hn hB C sg hsg hsize
  have hc := hn (C.image sg) (by
    rintro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact hsg x hx)
  have hcard : ((C.image sg).card : ℝ) * l < C.card := calc
    _ ≤ (l : ℝ) * (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 2)) := by
      rw [mul_comm ((C.image sg).card : ℝ)]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := hB
    _ < _ := hsize
  have hcard' : (C.image sg).card * l < C.card := by exact_mod_cast hcard
  obtain ⟨r, hr, h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x hx => Finset.mem_image_of_mem sg hx) hcard'
  exact ⟨r, hr, h.le⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
