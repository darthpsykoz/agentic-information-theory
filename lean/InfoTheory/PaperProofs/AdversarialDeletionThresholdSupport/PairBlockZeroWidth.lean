import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairDirect

/-! The zero-selected-width case in the block lemma. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private def nonemptyAt (g : List ℕ) (i : ℕ) : ℕ := if 0 < g.getD i 0 then 1 else 0

private theorem zeroWidth_unit_match (a b : ℕ) :
    1+nonemptyAt [a] 0 * nonemptyAt [b] 0 ≤
      pairLcsLength (unitGapWord false [a]) (unitGapWord false [b]) := by
  have hA (ha : 0 < a) : [true,false] <+ unitGapWord false [a] := by
    have h : [false] <+ List.replicate a false := by simpa [List.replicate_sublist_iff] using ha.ne'
    simpa [unitGapWord] using h.cons₂ true
  have hB (hb : 0 < b) : [true,false] <+ unitGapWord false [b] := by
    have h : [false] <+ List.replicate b false := by simpa [List.replicate_sublist_iff] using hb.ne'
    simpa [unitGapWord] using h.cons₂ true
  have hbase : 1 ≤ pairLcsLength (unitGapWord false [a]) (unitGapWord false [b]) := by
    have h₁ : [true] <+ unitGapWord false [a] := by simp [unitGapWord]
    have h₂ : [true] <+ unitGapWord false [b] := by simp [unitGapWord]
    exact le_pairLcsLength h₁ h₂
  simp only [nonemptyAt,List.getD_cons_zero]
  split_ifs with ha hb
  · exact le_pairLcsLength (hA ha) (hB hb)
  · simpa using hbase
  · simpa [zero_mul] using hbase
  · simpa using hbase

private theorem zeroWidth_pointwise (first second : List ℕ) (hlen : first.length=second.length) :
    first.length + ∑ i ∈ Finset.range first.length, nonemptyAt first i * nonemptyAt second i ≤
      pairLcsLength (unitGapWord false first) (unitGapWord false second) := by
  induction first generalizing second with
  | nil => simp
  | cons a first ih =>
    cases second with
    | nil => simp at hlen
    | cons b second =>
      have hlen' : first.length=second.length := Nat.succ.inj hlen
      have h₁ := zeroWidth_unit_match a b
      have h₂ := ih second hlen'
      have h₃ : pairLcsLength (unitGapWord false [a]) (unitGapWord false [b]) +
          pairLcsLength (unitGapWord false first) (unitGapWord false second) ≤
            pairLcsLength (unitGapWord false (a::first)) (unitGapWord false (b::second)) := by
        simpa [unitGapWord, Fin.sum_univ_two] using
          (piecewise_pairLcsLength_le (k:=2) [] ![unitGapWord false [a],unitGapWord false first]
            ![unitGapWord false [b],unitGapWord false second])
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [nonemptyAt,List.getD_cons_succ,List.getD_cons_zero] at h₁ h₂ ⊢
      omega

/-- Width-one deficit is exactly the number of empty gaps. -/
theorem pair_one_deficit_eq_empty (gaps : List ℕ) (B : ℕ) :
    slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) B 1 1 =
      (B : ℝ)-∑ j ∈ Finset.range B, (nonemptyAt gaps j : ℝ) := by
  unfold slidingDeficit
  simp only [Nat.add_sub_cancel,windowZeroCount,Finset.sum_range_one,add_zero,Nat.cast_one,div_one,
    ← Finset.sum_sub_distrib,show (B : ℝ)=∑ _ ∈ Finset.range B,(1 : ℝ) by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 < gaps.getD j 0
  · have hh : (1 : ℝ) ≤ (gaps.getD j 0 : ℝ) := by exact_mod_cast h
    simp only [nonemptyAt,h,ite_true,Nat.cast_one,sub_self,max_eq_right (sub_nonpos.mpr hh)]
  · have hh : gaps.getD j 0 = 0 := Nat.eq_zero_of_not_pos h
    simp only [nonemptyAt,hh,Nat.cast_zero,sub_zero,Nat.lt_irrefl 0,ite_false,max_eq_left zero_le_one]

/-- If the class's common selected width is zero, matching the units' ones
and a zero in every pair of nonempty gaps gives the $9/16$ average gain. -/
theorem pairBlock_zeroWidth_mean {A : Type*} (C : Finset A) (hC : C.Nonempty) (gaps : A → List ℕ)
    {B : ℕ} (hB : 0 < B) (hlen : ∀ w ∈ C, (gaps w).length = B)
    (hv : ∀ w ∈ C, pairSelectedWidth (fun j => ((gaps w).getD j 0 : ℝ)) B = 0) :
    (1+9/16 : ℝ)*(B : ℝ) ≤ pairMean C (fun a b =>
      pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
  let S := Finset.range B
  let s (w : A) (i : ℕ) := (nonemptyAt (gaps w) i : ℝ)
  let m (i : ℕ) := pairDirect_wordMean C (fun w => s w i)
  have hcut (w : A) (hw : w ∈ C) : (3/4 : ℝ)*(B : ℝ) ≤ ∑ i ∈ S, s w i := by
    have hh := (pairSelectedWidth_spec (fun j => ((gaps w).getD j 0 : ℝ)) B).2.2 1
    rw [hv w hw,pair_one_deficit_eq_empty] at hh
    have h := hh (by decide) (Nat.one_le_of_lt hB)
    change (3/4 : ℝ)*(B : ℝ) ≤ ∑ j ∈ Finset.range B, (nonemptyAt (gaps w) j : ℝ)
    linarith only [h]
  have hm := pairDirect_wordMean_le_of_forall C hC (fun w => ∑ i ∈ S, s w i) hcut
  unfold pairDirect_wordMean at hm
  rw [Finset.sum_comm,Finset.sum_div] at hm
  change (3/4 : ℝ)*(B : ℝ) ≤ ∑ i ∈ S, m i at hm
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hc : (S.card : ℝ) = B := by simp [S]
  have hcs := sq_sum_le_card_mul_sum_sq (s:=S) (f:=m)
  rw [hc] at hcs
  have hgain : (9/16 : ℝ)*(B : ℝ) ≤ ∑ i ∈ S, (m i)^2 := by
    have hsq := (pow_le_pow_left₀ (show 0 ≤ (3/4 : ℝ)*(B : ℝ) by positivity) hm 2).trans hcs
    apply le_of_mul_le_mul_left _ hB'
    nlinarith only [hsq]
  have hL : pairMean C (fun a b => (B : ℝ)+(∑ i ∈ S, s a i*s b i)/1) ≤
      pairMean C (fun a b => pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
    unfold pairMean
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    have h := zeroWidth_pointwise (gaps a) (gaps b) ((hlen a ha).trans (hlen b hb).symm)
    rw [hlen a ha] at h
    dsimp only [s,S]
    simpa only [div_one,Nat.cast_sum,Nat.cast_mul,Nat.cast_add] using (show
      ((B + ∑ i ∈ Finset.range B, nonemptyAt (gaps a) i * nonemptyAt (gaps b) i : ℕ) : ℝ) ≤ _ by
        exact_mod_cast h)
  rw [pairDirect_mean_sum_product C hC S s B 1 zero_lt_one,div_one] at hL
  dsimp only [m] at hgain
  linarith only [hL,hgain]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
