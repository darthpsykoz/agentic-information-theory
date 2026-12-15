import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairDirect
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarkConcentration

/-! Forming the actual sequence of leader steps from the marked cells. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Number of marked units in one step. -/
def PairTraversalStep.markedWidth : PairTraversalStep → ℕ
  | .single _ => 0
  | .marked g _ => g.length

private theorem single_steps_gaps (g : List ℕ) :
    (g.map PairTraversalStep.single).flatMap PairTraversalStep.leaderGaps = g := by
  induction g <;> simp_all [PairTraversalStep.leaderGaps]

private theorem single_steps_tallies (g : List ℕ) :
    ((g.map PairTraversalStep.single).map PairTraversalStep.markedWidth).sum = 0 ∧
    ((g.map PairTraversalStep.single).map PairTraversalStep.excess).sum = 0 := by
  induction g <;> simp_all [PairTraversalStep.markedWidth,PairTraversalStep.excess]

/-- Every positive marked cell becomes one marked step. The unmarked cells
and the remaining units become singles, in the original order. -/
theorem exists_pairLeader_consecutive_plan (g : List ℕ) (v q : ℕ) (mark : ℕ → Bool)
    (hq : q*v ≤ g.length)
    (hpos : ∀ i < q, mark i → 0 < pairNatCellExcess g (i*v) v) :
    ∃ steps : List PairTraversalStep,
      steps.flatMap PairTraversalStep.leaderGaps = g ∧
      (steps.map PairTraversalStep.markedWidth).sum = (∑ i ∈ Finset.range q, if mark i then v else 0) ∧
      (steps.map PairTraversalStep.excess).sum =
        (∑ i ∈ Finset.range q, if mark i then pairNatCellExcess g (i*v) v else 0) ∧
      (∀ step ∈ steps, ∀ h : 0 < step.excess, ∃ i < q, mark i ∧
        step.leaderGaps = (g.drop (i*v)).take v) := by
  induction q generalizing g mark with
  | zero =>
    refine ⟨g.map PairTraversalStep.single,single_steps_gaps _,?_,?_,?_⟩
    · simpa using (single_steps_tallies g).1
    · simpa using (single_steps_tallies g).2
    · intro step h hpos'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      simp [PairTraversalStep.excess] at hpos'
  | succ q ih =>
    have hv : v ≤ g.length := by rw [Nat.succ_mul] at hq; omega
    have htail : q*v ≤ (g.drop v).length := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hq
      omega
    have hshift (i : ℕ) : pairNatCellExcess (g.drop v) (i*v) v =
        pairNatCellExcess g ((i+1)*v) v := by
      simp only [pairNatCellExcess,List.drop_drop,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_comm v (i*v)]
    obtain ⟨steps,hs,hw,he,hc⟩ := ih (g.drop v) (fun i => mark (i+1)) htail
      (fun i hi hm => (hshift i).symm ▸ hpos (i+1) (by omega) hm)
    have hwidth : (g.take v).length = v := by simp [List.length_take,min_eq_left hv]
    have hpos' (hm : mark 0) : (g.take v).length < (g.take v).sum := by
      have hh := hpos 0 (Nat.zero_lt_succ q) hm
      rw [hwidth]
      simpa [pairNatCellExcess, Nat.sub_pos_iff_lt] using hh
    have hzero : (g.take v).sum-v = pairNatCellExcess g 0 v := by simp [pairNatCellExcess]
    have hW : (∑ i ∈ Finset.range (q+1), if mark i then v else 0) =
        (if mark 0 then v else 0)+(steps.map PairTraversalStep.markedWidth).sum := by
      rw [Finset.sum_range_succ',hw,add_comm]
    have hE : (∑ i ∈ Finset.range (q+1), if mark i then pairNatCellExcess g (i*v) v else 0) =
        (if mark 0 then pairNatCellExcess g 0 v else 0)+(steps.map PairTraversalStep.excess).sum := by
      rw [Finset.sum_range_succ',he]
      simp_rw [hshift]
      simp only [Nat.zero_mul,add_comm]
    have hshifted (step : PairTraversalStep) (hs' : step ∈ steps) (hp : 0 < step.excess) :
        ∃ i < q+1, mark i ∧ step.leaderGaps = (g.drop (i*v)).take v := by
      obtain ⟨i,hi,hm,hg⟩ := hc step hs' hp
      refine ⟨i+1,by omega,hm,?_⟩
      simpa only [List.drop_drop,Nat.add_mul,Nat.one_mul,Nat.add_comm v] using hg
    by_cases hm : mark 0
    · let first := PairTraversalStep.marked (g.take v) (hpos' hm)
      refine ⟨first::steps,?_,?_,?_,?_⟩
      · simp [first,PairTraversalStep.leaderGaps,hs,List.take_append_drop]
      · simp [first,PairTraversalStep.markedWidth,hwidth,hW,hm]
      · simp [first,PairTraversalStep.excess,hwidth,hzero,hE,hm]
      · intro step h hp
        rcases List.mem_cons.mp h with rfl | ht
        · exact ⟨0,Nat.zero_lt_succ q,hm,by simp [first,PairTraversalStep.leaderGaps]⟩
        · exact hshifted step ht hp
    · let first := (g.take v).map PairTraversalStep.single
      refine ⟨first++steps,?_,?_,?_,?_⟩
      · simp only [first,List.flatMap_append,single_steps_gaps,hs,List.take_append_drop]
      · simp only [first,List.map_append,List.sum_append,(single_steps_tallies (g.take v)).1,hW,if_neg hm,zero_add]
      · simp only [first,List.map_append,List.sum_append,(single_steps_tallies (g.take v)).2,hE,if_neg hm,zero_add]
      · intro step h hp
        rcases List.mem_append.mp h with hh | hh
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
          simp [PairTraversalStep.excess] at hp
        · exact hshifted step hh hp

/-- On any positive-weight piece outcome, a marked cell has strictly positive
excess, so it can be used as an actual marked leader step. -/
theorem pairPieceMark_positive_excess (g : ℕ → ℝ) (a N : ℕ) {v : ℕ}
    {k β : ℝ} (ω : PairPieceOutcome N v)
    (hω : 0 < pairPieceMarkWeight g a N v k β ω)
    (x : phaseWindowStarts N v ω.1.val) (hm : ω.2 x) :
    k*(v : ℝ) < pairCellExcess g (a+x.val) v := by
  by_contra! h
  have hprob : pairMarkProbability (pairCellExcess g (a+x.val) v) k β v = 0 := by
    simp only [pairMarkProbability,max_eq_right (sub_nonpos.mpr h),zero_div,min_eq_right zero_le_one]
  have hprod : pairMarkWeight (fun y : phaseWindowStarts N v ω.1.val =>
      pairMarkProbability (pairCellExcess g (a+y.val) v) k β v) ω.2 = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [hm,hprob]
  unfold pairPieceMarkWeight at hω
  rw [hprod,zero_div] at hω
  exact (lt_irrefl 0) hω

/-- A positive-probability phase outcome is realized as an ordered plan on
the actual gap list, with exactly its marked width and excess. -/
theorem exists_pairLeader_piece_plan (gaps : List ℕ) {v : ℕ} (hv : 0 < v)
    {k β : ℝ} (hk : 0 ≤ k) (_hβ : 0 < β) (ω : PairPieceOutcome gaps.length v)
    (hω : 0 < pairPieceMarkWeight (fun j => (gaps.getD j 0 : ℝ)) 0 gaps.length v k β ω) :
    ∃ steps : List PairTraversalStep,
      steps.flatMap PairTraversalStep.leaderGaps = gaps ∧
      (steps.map PairTraversalStep.markedWidth).sum =
        (∑ x : phaseWindowStarts gaps.length v ω.1.val, if ω.2 x then v else 0) ∧
      ((steps.map PairTraversalStep.excess).sum : ℝ) =
        pairPieceMarkedExcess (fun j => (gaps.getD j 0 : ℝ)) 0 gaps.length v ω ∧
      (∀ step ∈ steps, 0 < step.excess → ∃ x : phaseWindowStarts gaps.length v ω.1.val,
        ω.2 x ∧ step.leaderGaps = (gaps.drop x.val).take v) := by
  classical
  let φ := ω.1.val
  let q := (gaps.length-φ)/v
  let C := phaseWindowStarts gaps.length v φ
  let markStart (x : ℕ) : Bool := if h : x ∈ C then ω.2 ⟨x,h⟩ else false
  let mark (i : ℕ) := markStart (φ+i*v)
  have hmap := phaseWindowStarts_eq_map (B:=gaps.length) hv ω.1.isLt
  have hcell (i : ℕ) (hi : i < q) : φ+i*v ∈ C := by
    change φ+i*v ∈ phaseWindowStarts gaps.length v ω.1.val
    rw [hmap]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have htailShift (i : ℕ) : pairNatCellExcess (gaps.drop φ) (i*v) v =
      pairNatCellExcess gaps (φ+i*v) v := by simp [pairNatCellExcess,List.drop_drop]
  have hpos (i : ℕ) (hi : i < q) (hm : mark i) :
      0 < pairNatCellExcess (gaps.drop φ) (i*v) v := by
    have hc := hcell i hi
    have hmark : ω.2 ⟨φ+i*v,hc⟩ := by simpa only [mark,markStart,hc,dite_true] using hm
    have h := pairPieceMark_positive_excess _ 0 gaps.length ω hω ⟨φ+i*v,hc⟩ hmark
    simp only [zero_add,real_window_gain_of_nat] at h
    rw [htailShift]
    exact_mod_cast (mul_nonneg hk (Nat.cast_nonneg v)).trans_lt h
  have hq : q*v ≤ (gaps.drop φ).length := by
    rw [List.length_drop]
    exact Nat.div_mul_le_self _ _
  obtain ⟨steps,hs,hw,he,hc⟩ :=
    exists_pairLeader_consecutive_plan (gaps.drop φ) v q mark hq hpos
  let initial := (gaps.take φ).map PairTraversalStep.single
  let result := initial++steps
  refine ⟨result,?_,?_,?_,?_⟩
  · simp only [result,initial,List.flatMap_append,single_steps_gaps,hs,List.take_append_drop]
  · simp only [result,List.map_append,List.sum_append,initial,(single_steps_tallies _).1,zero_add,hw]
    have hsum : (∑ x : C, if ω.2 x then v else 0) =
        ∑ x ∈ C, if markStart x then v else 0 := by
      rw [← Finset.sum_coe_sort C (fun x => if markStart x then v else 0)]
      exact Finset.sum_congr rfl fun x _ => by simp [markStart,x.property]
    change _ = ∑ x : C, if ω.2 x then v else 0
    rw [hsum,show C=phaseWindowStarts gaps.length v ω.1.val from rfl,hmap,Finset.sum_map]
    rfl
  · simp only [result,List.map_append,List.sum_append,initial,(single_steps_tallies _).2,zero_add,he]
    unfold pairPieceMarkedExcess
    simp only [zero_add,real_window_gain_of_nat]
    let f (x : ℕ) := if markStart x then (pairNatCellExcess gaps x v : ℝ) else 0
    have hsum : (∑ x : C, if ω.2 x then (pairNatCellExcess gaps x.val v : ℝ) else 0) =
        ∑ x ∈ C, f x := by
      rw [← Finset.sum_coe_sort C f]
      exact Finset.sum_congr rfl fun x _ => by simp [f,markStart,x.property]
    change _ = ∑ x : C, if ω.2 x then (pairNatCellExcess gaps x.val v : ℝ) else 0
    rw [hsum,show C=phaseWindowStarts gaps.length v ω.1.val from rfl,hmap,Finset.sum_map,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change ((if mark i then pairNatCellExcess (gaps.drop φ) (i*v) v else 0 : ℕ) : ℝ) =
      if mark i then (pairNatCellExcess gaps (φ+i*v) v : ℝ) else 0
    rw [htailShift]
    split_ifs <;> simp
  · intro step hh hp
    rcases List.mem_append.mp hh with hpre | hstep
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hpre
      simp [PairTraversalStep.excess] at hp
    · obtain ⟨i,hi,hm,hgi⟩ := hc step hstep hp
      have hmem := hcell i hi
      refine ⟨⟨φ+i*v,hmem⟩,?_,?_⟩
      · simpa only [mark,markStart,hmem,dite_true] using hm
      · simpa only [List.drop_drop] using hgi

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
