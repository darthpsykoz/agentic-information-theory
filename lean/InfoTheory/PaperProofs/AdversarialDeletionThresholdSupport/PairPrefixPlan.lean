import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairLeaderPlan

/-! The balanced partition of the leader prefix and concatenation of its plans. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The cuts of the partition into piece lengths differing by at most one. -/
def pairPieceStart (A ν i : ℕ) : ℕ := i*(A/ν)+min i (A%ν)

def pairPieceWidth (A ν i : ℕ) : ℕ := A/ν + if i < A%ν then 1 else 0

private theorem pairPieceStart_succ (A ν i : ℕ) :
    pairPieceStart A ν (i+1)=pairPieceStart A ν i+pairPieceWidth A ν i := by
  unfold pairPieceStart pairPieceWidth
  rw [Nat.succ_mul]
  by_cases hi : i < A%ν
  · rw [if_pos hi,min_eq_left (Nat.succ_le_of_lt hi),min_eq_left hi.le]
    omega
  · have hi' : A%ν ≤ i := Nat.le_of_not_gt hi
    rw [if_neg hi,min_eq_right (hi'.trans (Nat.le_succ _)),min_eq_right hi']
    omega

private theorem pairPieceStart_last (A : ℕ) {ν : ℕ} (hν : 0 < ν) :
    pairPieceStart A ν ν = A := by
  unfold pairPieceStart
  rw [min_eq_right (Nat.mod_lt A hν).le]
  exact Nat.div_add_mod _ _

private theorem pairPieceStart_mono (A ν : ℕ) : Monotone (pairPieceStart A ν) :=
  fun n m h => Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min_right _ h)

theorem pairPiece_end_le (A : ℕ) {ν i : ℕ} (hi : i < ν) :
    pairPieceStart A ν i+pairPieceWidth A ν i ≤ A := by
  rw [← pairPieceStart_succ]
  exact (pairPieceStart_mono A ν (Nat.succ_le_of_lt hi)).trans_eq
    (pairPieceStart_last _ (Nat.zero_le i |>.trans_lt hi))

theorem pairPieceWidth_sum (A : ℕ) {ν : ℕ} (hν : 0 < ν) :
    (∑ i : Fin ν, pairPieceWidth A ν i.val) = A := by
  have hsum (j : ℕ) : (∑ i ∈ Finset.range j, pairPieceWidth A ν i) =
      pairPieceStart A ν j := by
    induction j with
    | zero => simp [pairPieceStart]
    | succ j ih => rw [Finset.sum_range_succ, ih, pairPieceStart_succ]
  rw [Fin.sum_univ_eq_sum_range,hsum,pairPieceStart_last A hν]

theorem pairPieceWidth_le (A : ℕ) {ν : ℕ} (hν : 0 < ν) (i : ℕ) :
    (pairPieceWidth A ν i : ℝ) ≤ (A : ℝ)/ν+1 := by
  have hdiv : ((A/ν : ℕ) : ℝ) ≤ (A : ℝ)/ν := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hν)).mpr
    exact_mod_cast Nat.div_mul_le_self A ν
  unfold pairPieceWidth
  push_cast
  split_ifs <;> linarith

/-- Exactly the units in one piece of the balanced leader prefix. -/
abbrev pairGapPiece (gaps : List ℕ) (A ν i : ℕ) :=
  (gaps.drop (pairPieceStart A ν i)).take (pairPieceWidth A ν i)

theorem pairGapPiece_length (gaps : List ℕ) {A ν i : ℕ} (hA : A≤gaps.length) (hi : i<ν) :
    (pairGapPiece gaps A ν i).length = pairPieceWidth A ν i := by
  have hb := (pairPiece_end_le A hi).trans hA
  unfold pairGapPiece
  rw [List.length_take,List.length_drop,min_eq_left (by omega)]

theorem pairGapPieces_flatten (gaps : List ℕ) (A : ℕ) {ν : ℕ} (hν : 0 < ν) :
    (List.ofFn (fun i : Fin ν => pairGapPiece gaps A ν i.val)).flatten = gaps.take A := by
  have h (j : ℕ) :
      (List.ofFn (fun i : Fin j => pairGapPiece gaps A ν i.val)).flatten =
        gaps.take (pairPieceStart A ν j) := by
    induction j with
    | zero => simp [pairPieceStart]
    | succ j ih =>
      rw [List.ofFn_succ',List.concat_eq_append, List.flatten_append]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Fin.val_castSucc,Fin.val_last]
      rw [ih,pairPieceStart_succ,List.take_add]
  exact (h ν).trans (by rw [pairPieceStart_last A hν])

private theorem flatten_plan_gaps {ν : ℕ} (steps : Fin ν → List PairTraversalStep) :
    ((List.ofFn steps).flatten.flatMap PairTraversalStep.leaderGaps) =
      (List.ofFn (fun i => (steps i).flatMap PairTraversalStep.leaderGaps)).flatten := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.flatMap_append]
    rw [ih]

private theorem flatten_plan_sum {ν : ℕ} (steps : Fin ν → List PairTraversalStep)
    (f : PairTraversalStep → ℕ) :
    ((List.ofFn steps).flatten.map f).sum = ∑ i, ((steps i).map f).sum := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.map_append,List.sum_append,Fin.sum_univ_succ]
    rw [ih]

set_option maxHeartbeats 900000 in
/-- The concatenated plan acts on the full leader prefix, and realizes the
exact marked-width and excess totals of the piece outcomes. -/
theorem exists_pairLeader_prefix_plan (gaps : List ℕ) {A ν v : ℕ}
    (_hA : A≤gaps.length) (hν : 0 < ν) (hv : 0 < v) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 < β)
    (ω : ∀ i : Fin ν, PairPieceOutcome (pairGapPiece gaps A ν i.val).length v)
    (hω : ∀ i : Fin ν, 0 < pairPieceMarkWeight
      (fun j => ((pairGapPiece gaps A ν i.val).getD j 0 : ℝ)) 0
      (pairGapPiece gaps A ν i.val).length v k β (ω i)) :
    ∃ steps : List PairTraversalStep,
      steps.flatMap PairTraversalStep.leaderGaps = gaps.take A ∧
      (steps.map PairTraversalStep.markedWidth).sum = (∑ i : Fin ν, ∑ x :
        phaseWindowStarts (pairGapPiece gaps A ν i.val).length v (ω i).1.val,
          if (ω i).2 x then v else (0 : ℕ)) ∧
      ((steps.map PairTraversalStep.excess).sum : ℝ) =
        (∑ i : Fin ν, pairPieceMarkedExcess (fun j => ((pairGapPiece gaps A ν i.val).getD j 0 : ℝ)) 0
          (pairGapPiece gaps A ν i.val).length v (ω i)) ∧
      (∀ step ∈ steps, 0 < step.excess → ∃ i : Fin ν,
        ∃ x : phaseWindowStarts (pairGapPiece gaps A ν i.val).length v (ω i).1.val,
          (ω i).2 x ∧ step.leaderGaps = ((pairGapPiece gaps A ν i.val).drop x.val).take v) := by
  classical
  choose steps hs hw he hm using fun i : Fin ν =>
    exists_pairLeader_piece_plan (pairGapPiece gaps A ν i.val) hv hk hβ (ω i) (hω i)
  refine ⟨(List.ofFn steps).flatten,?_,?_,?_,?_⟩
  · rw [flatten_plan_gaps]
    simp only [hs]
    exact pairGapPieces_flatten gaps A hν
  · rw [flatten_plan_sum]
    exact Finset.sum_congr rfl fun i _ => hw i
  · rw [flatten_plan_sum,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => he i
  · intro step hstep hp
    obtain ⟨piece,hpiece,hin⟩ := List.mem_flatten.mp hstep
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hpiece
    obtain ⟨x,hmark,hg⟩ := hm i step hin hp
    exact ⟨i,x,hmark,hg⟩

theorem pairSlice_window_eq (gaps : List ℕ) (a N : ℕ) {x v : ℕ} (hx : x+v ≤ N) :
    (((gaps.drop a).take N).drop x).take v = (gaps.drop (a+x)).take v := by
  rw [List.drop_take,List.take_take,min_eq_left (by omega),List.drop_drop]

private theorem pairPieceCell_global (gaps : List ℕ) (a N : ℕ) {v : ℕ}
    {φ : Fin v} (x : phaseWindowStarts ((gaps.drop a).take N).length v φ.val) :
    pairCellExcess (fun j => (((gaps.drop a).take N).getD j 0 : ℝ)) x.val v =
      pairCellExcess (fun j => (gaps.getD j 0 : ℝ)) (a+x.val) v := by
  obtain ⟨_,_,hx⟩ := ((mem_phaseWindowStarts (Nat.zero_le _ |>.trans_lt φ.isLt) φ.isLt).mp x.property)
  have hx' : x.val+v ≤ N := hx.trans (List.length_take_le _ _)
  unfold pairCellExcess
  rw [windowZeroCount_list,windowZeroCount_list,pairSlice_window_eq gaps a N hx']

theorem pairPieceMarkWeight_global (gaps : List ℕ) (a N : ℕ) {v : ℕ} (k β : ℝ)
    (ω : PairPieceOutcome ((gaps.drop a).take N).length v) :
    pairPieceMarkWeight (fun j => (((gaps.drop a).take N).getD j 0 : ℝ)) 0
      ((gaps.drop a).take N).length v k β ω =
    pairPieceMarkWeight (fun j => (gaps.getD j 0 : ℝ)) a ((gaps.drop a).take N).length v k β ω := by
  unfold pairPieceMarkWeight
  simp only [zero_add,pairPieceCell_global]

theorem pairPieceMarkedExcess_global (gaps : List ℕ) (a N : ℕ) {v : ℕ}
    (ω : PairPieceOutcome ((gaps.drop a).take N).length v) :
    pairPieceMarkedExcess (fun j => (((gaps.drop a).take N).getD j 0 : ℝ)) 0
      ((gaps.drop a).take N).length v ω =
    pairPieceMarkedExcess (fun j => (gaps.getD j 0 : ℝ)) a ((gaps.drop a).take N).length v ω := by
  unfold pairPieceMarkedExcess
  simp only [zero_add,pairPieceCell_global]

set_option maxHeartbeats 1000000 in
/-- A positive outcome of the actual whole-prefix product law gives a
realized leader plan whose marked cells are literal subwindows of the block. -/
theorem exists_pairLeader_prefix_global_plan (gaps : List ℕ) {A ν v : ℕ}
    (hA : A≤gaps.length) (hν : 0 < ν) (hv : 0 < v) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 < β)
    (ω : ∀ i : Fin ν, PairPieceOutcome (pairGapPiece gaps A ν i.val).length v)
    (hω : 0 < pairPieceProductWeight (fun i : Fin ν => pairPieceMarkWeight
      (fun j => (gaps.getD j 0 : ℝ)) (pairPieceStart A ν i.val)
      (pairGapPiece gaps A ν i.val).length v k β) ω) :
    ∃ steps : List PairTraversalStep,
      steps.flatMap PairTraversalStep.leaderGaps = gaps.take A ∧
      (steps.map PairTraversalStep.markedWidth).sum = (∑ i : Fin ν, ∑ x :
        phaseWindowStarts (pairGapPiece gaps A ν i.val).length v (ω i).1.val,
          if (ω i).2 x then v else (0 : ℕ)) ∧
      ((steps.map PairTraversalStep.excess).sum : ℝ) =
        (∑ i : Fin ν, pairPieceMarkedExcess (fun j => (gaps.getD j 0 : ℝ)) (pairPieceStart A ν i.val)
          (pairGapPiece gaps A ν i.val).length v (ω i)) ∧
      (∀ step ∈ steps, 0 < step.excess → ∃ a : ℕ,
        a+v ≤ A ∧ step.leaderGaps = (gaps.drop a).take v) := by
  have hpos (i : Fin ν) : 0 < pairPieceMarkWeight
      (fun j => ((pairGapPiece gaps A ν i.val).getD j 0 : ℝ)) 0
      (pairGapPiece gaps A ν i.val).length v k β (ω i) := by
    unfold pairGapPiece
    rw [pairPieceMarkWeight_global]
    apply lt_of_le_of_ne (pairPieceMarkWeight_nonneg _ _ _ _ _ hβ.le _)
    intro hi
    have hzero := Finset.prod_eq_zero (Finset.mem_univ i)
      (f := fun j : Fin ν => pairPieceMarkWeight (fun t => (gaps.getD t 0 : ℝ))
        (pairPieceStart A ν j.val) (pairGapPiece gaps A ν j.val).length v k β (ω j)) hi.symm
    exact (ne_of_gt hω) hzero
  obtain ⟨steps,hs,hw,he,hm⟩ := exists_pairLeader_prefix_plan gaps hA hν hv hk hβ ω hpos
  refine ⟨steps,hs,hw,he.trans ?_,?_⟩
  · exact Finset.sum_congr rfl fun i _ => by
      unfold pairGapPiece
      exact pairPieceMarkedExcess_global _ _ _ (ω i)
  · intro step hs' hp
    obtain ⟨i,x,_,hstep⟩ := hm step hs' hp
    obtain ⟨_,_,hx⟩ := (mem_phaseWindowStarts hv (ω i).1.isLt).mp x.property
    have hx' : x.val+v ≤ pairPieceWidth A ν i.val := by
      exact hx.trans_eq (pairGapPiece_length gaps hA i.isLt)
    refine ⟨pairPieceStart A ν i.val+x.val,?_,?_⟩
    · have hend := pairPiece_end_le A i.isLt
      omega
    · rw [hstep]
      exact pairSlice_window_eq gaps _ _ hx'

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
