import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignatureActual

/-! The total exceptional and remainder width in an actual signature. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Good complete blocks, with the remainder in the final slot marked bad. -/
noncomputable def pairWordBlockGood (w : List Bool) (l d : ℕ) (hd : d≤pairWordPaddedLogLength w)
    (i : Fin (pairWordCompleteBlockCount w d+1)) : Bool :=
  Fin.lastCases false (fun j => pairWordGoodBlock w l d ⟨j.val,j.isLt.trans_le (pairWordFullBlockCount_le w hd)⟩) i

/-- Within the chosen partition, every bad low-density complete block is
exceptional, and the actual remainder has width at most one block. -/
theorem pairWordBadWidth_le (w : List Bool) {l d : ℕ} (hl : 0<l) (hld : l≤d)
    (hM : 0<pairWordMajorityCount w) (hd : d≤pairWordPaddedLogLength w)
    (hbad : let T := pairWordPaddedLogLength w
      let Γ := pairThresholdRationals l
      let cfg := regularityCoordinate T l Γ (pairThresholdRationals_pos l)
      let hL := regularityCoordinate_last_le T l Γ (pairThresholdRationals_pos l)
      regularityParentMass (regularityDyadicExceptionalBlock (pairPaddedGap (pairWordGaps w)) cfg hL T d l)*
        ((2^T : ℕ) : ℝ) ≤ ((2^T : ℕ) : ℝ)/(l : ℝ)) :
    (∑ i, if pairWordBlockGood w l d hd i = false ∧
      (pairWordBlockGaps w d i).sum≤2*pairWordBlockWidth w d i then (pairWordBlockWidth w d i : ℝ) else 0) ≤
      4*(pairWordMajorityCount w : ℝ)/l := by
  classical
  let T := pairWordPaddedLogLength w
  let M := pairWordMajorityCount w
  let B := 2^(T-d)
  let P := 2^T
  let k := pairWordCompleteBlockCount w d
  let e : Fin k ↪ Fin (2^d) := Fin.castLEEmb (pairWordFullBlockCount_le w hd)
  let bad (i : Fin (2^d)) := pairWordExceptional w l d i = true
  let S (i : Fin (k+1)) : ℝ :=
    if pairWordBlockGood w l d hd i = false ∧ (pairWordBlockGaps w d i).sum≤2*pairWordBlockWidth w d i
      then pairWordBlockWidth w d i else 0
  have hB' : 0 < B := by dsimp [B]; positivity
  have hP : P=2^d*B := by dsimp only [P,B]; rw [← pow_add,Nat.add_sub_of_le hd]
  have hE (i : Fin k) : S i.castSucc ≤ if bad (e i) then (B : ℝ) else 0 := by
    unfold S pairWordBlockGood pairWordBlockGaps pairWordBlockWidth
    simp only [Fin.lastCases_castSucc]
    change (if pairWordGoodBlock w l d (e i) = false ∧ (pairWordFullBlock w d i.val).sum≤2*B then
      (B : ℝ) else 0) ≤ _
    by_cases hx : bad (e i)
    · rw [if_pos hx]
      split_ifs
      · exact le_rfl
      · positivity
    · rw [if_neg hx]
      have he : pairWordExceptional w l d (e i)=false := Bool.eq_false_iff.mpr hx
      have hg : ¬(pairWordGoodBlock w l d (e i) = false ∧ (pairWordFullBlock w d i.val).sum≤2*B) := by
        intro hh
        have H := hh.1
        unfold pairWordGoodBlock at H
        rw [he] at H
        have hZ : (pairWordFullBlock w d (e i).val).sum≤2*2^(pairWordPaddedLogLength w-d) := hh.2
        simp [hZ] at H
      simp [hg]
  have hE' : (∑ i : Fin k, S i.castSucc) ≤ ∑ i : Fin (2^d), if bad i then (B : ℝ) else 0 := by
    calc
      _ ≤ ∑ i : Fin k, if bad (e i) then (B : ℝ) else 0 := Finset.sum_le_sum fun i _ => hE i
      _ = ∑ i ∈ Finset.univ.map e, if bad i then (B : ℝ) else 0 := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by split_ifs <;> positivity)
  have hmass : (∑ i : Fin (2^d), if bad i then (B : ℝ) else 0) = regularityParentMass bad*(P : ℝ) := by
    unfold regularityParentMass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : bad i
    · simp only [hh,ite_true]
      rw [hP,Nat.cast_mul]
      field_simp
    · simp only [hh,ite_false,zero_div,zero_mul]
  have hmass' : regularityParentMass bad*(P : ℝ) ≤ (P : ℝ)/l := by
    have hEq : bad = regularityDyadicExceptionalBlock (pairPaddedGap (pairWordGaps w))
        (regularityCoordinate T l (pairThresholdRationals l) (pairThresholdRationals_pos l))
        (regularityCoordinate_last_le T l (pairThresholdRationals l) (pairThresholdRationals_pos l)) T d l := by
      funext i
      exact propext (by simp only [bad,pairWordExceptional,decide_eq_true_eq,T])
    rw [hEq]
    exact hbad
  have hRem : S (Fin.last k) ≤ B := by
    change S (Fin.last (pairWordCompleteBlockCount w d)) ≤ B
    unfold S pairWordBlockWidth
    simp only [Fin.lastCases_last]
    split_ifs
    · exact Nat.cast_le.mpr (Nat.mod_lt _ hB').le
    · positivity
  have hlB : (B : ℝ) ≤ (P : ℝ)/l := by
    have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    have hpow : l≤2^d := (Nat.le_of_lt (Nat.lt_pow_self (n:=l) (by decide : 1<2))).trans
      (Nat.pow_le_pow_right (by decide) hld)
    apply (le_div_iff₀ hl').mpr
    rw [hP,Nat.cast_mul,mul_comm (B : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpow) (Nat.cast_nonneg B)
  have hPM : (P : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast (pairPadExtent_bounds M hM).2.le
  have hdiv := div_le_div_of_nonneg_right hPM (Nat.cast_nonneg l)
  change (∑ i, S i) ≤ _
  rw [Fin.sum_univ_castSucc]
  rw [hmass] at hE'
  change (∑ i : Fin k, S i.castSucc) + S (Fin.last k) ≤ 4*(M : ℝ)/l
  ring_nf at hmass' hlB hdiv ⊢
  linarith only [hE',hmass',hRem,hlB,hdiv]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
