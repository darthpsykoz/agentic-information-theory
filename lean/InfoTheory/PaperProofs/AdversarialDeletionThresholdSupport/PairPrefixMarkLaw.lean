import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairPrefixPlan

/-! The finite law of marks on the balanced partition of a leader prefix. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

abbrev PairPrefixMarkOutcome (gaps : List ℕ) (A ν v : ℕ) :=
  ∀ i : Fin ν, PairPieceOutcome (pairGapPiece gaps A ν i.val).length v

noncomputable def pairPrefixMarkWeight (gaps : List ℕ) (A ν v : ℕ) (k β : ℝ)
    (ω : PairPrefixMarkOutcome gaps A ν v) : ℝ :=
  pairPieceProductWeight (fun i : Fin ν => pairPieceMarkWeight
    (fun j => (gaps.getD j 0 : ℝ)) (pairPieceStart A ν i.val)
    (pairGapPiece gaps A ν i.val).length v k β) ω

noncomputable def pairPrefixMarkedExcess (gaps : List ℕ) (A ν v : ℕ)
    (ω : PairPrefixMarkOutcome gaps A ν v) : ℝ :=
  ∑ i : Fin ν, pairPieceMarkedExcess (fun j => (gaps.getD j 0 : ℝ))
    (pairPieceStart A ν i.val) (pairGapPiece gaps A ν i.val).length v (ω i)

noncomputable def pairPrefixMarkedWidth (gaps : List ℕ) (A ν v : ℕ)
    (ω : PairPrefixMarkOutcome gaps A ν v) : ℝ :=
  ∑ i : Fin ν, pairPieceMarkedWidth (pairGapPiece gaps A ν i.val).length v (ω i)

theorem pairPrefixMarkWeight_nonneg (gaps : List ℕ) (A ν v : ℕ) (k : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (ω : PairPrefixMarkOutcome gaps A ν v) :
    0 ≤ pairPrefixMarkWeight gaps A ν v k β ω := by
  exact pairPieceProductWeight_nonneg _ (fun _ => pairPieceMarkWeight_nonneg _ _ _ _ _ hβ) ω

theorem pairPrefixMarkWeight_sum_one (gaps : List ℕ) (A ν : ℕ) {v : ℕ} (hv : 0 < v) (k β : ℝ) :
    ∑ ω, pairPrefixMarkWeight gaps A ν v k β ω = 1 := by
  exact pairPieceProductWeight_sum_one _ (fun _ => pairPieceMarkWeight_sum_one _ _ _ hv k β)

theorem pairPrefixMarkedExcess_mean (gaps : List ℕ) (A ν : ℕ) {v : ℕ} (hv : 0 < v) (k β : ℝ) :
    let g := fun j => (gaps.getD j 0 : ℝ)
    (∑ ω, pairPrefixMarkWeight gaps A ν v k β ω * pairPrefixMarkedExcess gaps A ν v ω) =
      ∑ i : Fin ν, pairMarksMean g (pairPieceStart A ν i.val)
        (pairGapPiece gaps A ν i.val).length v k β (fun x => pairCellExcess g (pairPieceStart A ν i.val+x) v) := by
  dsimp only [pairPrefixMarkWeight,pairPrefixMarkedExcess]
  rw [pairPieceProduct_sum_mean _ _ (fun _ => pairPieceMarkWeight_sum_one _ _ _ hv k β)]
  exact Finset.sum_congr rfl fun i _ => pairPieceMarkedExcess_mean _ _ _ _ _ _

theorem pairPrefixMarkedWidth_mean (gaps : List ℕ) (A ν : ℕ) {v : ℕ} (hv : 0 < v) (k β : ℝ) :
    let g := fun j => (gaps.getD j 0 : ℝ)
    (∑ ω, pairPrefixMarkWeight gaps A ν v k β ω * pairPrefixMarkedWidth gaps A ν v ω) =
      ∑ i : Fin ν, pairMarksMean g (pairPieceStart A ν i.val)
        (pairGapPiece gaps A ν i.val).length v k β (fun _ => v) := by
  dsimp only [pairPrefixMarkWeight,pairPrefixMarkedWidth]
  rw [pairPieceProduct_sum_mean _ _ (fun _ => pairPieceMarkWeight_sum_one _ _ _ hv k β)]
  exact Finset.sum_congr rfl fun i _ => pairPieceMarkedWidth_mean _ _ _ _ _ _

private theorem sum_ofFn_flatten {ν : ℕ} (P : Fin ν → List ℕ) :
    (List.ofFn P).flatten.sum = ∑ i, (P i).sum := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    simp only [Fin.sum_univ_succ,List.ofFn_succ,List.flatten_cons,List.sum_append]
    rw [ih]

/-- A realized prefix outcome contributes at most the number of zeros in
that prefix, including when some pieces have no complete cell. -/
theorem pairPrefixMarkedExcess_bounds (gaps : List ℕ) {A ν v : ℕ} (hν : 0 < ν) (hv : 0 < v)
    (ω : PairPrefixMarkOutcome gaps A ν v) :
    0 ≤ pairPrefixMarkedExcess gaps A ν v ω ∧
      pairPrefixMarkedExcess gaps A ν v ω ≤ ((gaps.take A).sum : ℝ) := by
  unfold pairPrefixMarkedExcess
  let P (i : Fin ν) := pairGapPiece gaps A ν i.val
  have hpiece (i : Fin ν) := pairPieceMarkedExcess_bounds
    (fun j => (gaps.getD j 0 : ℝ)) (fun _ => Nat.cast_nonneg _) (pairPieceStart A ν i.val)
    (P i).length hv (ω i)
  refine ⟨Finset.sum_nonneg (fun i _ => (hpiece i).1),?_⟩
  have hZ (i : Fin ν) : windowZeroCount (fun j => (gaps.getD j 0 : ℝ)) (pairPieceStart A ν i.val)
      (P i).length = ((P i).sum : ℝ) := by
    rw [windowZeroCount_list]
    dsimp only [P,pairGapPiece]
    rw [List.length_take]
    exact congrArg (fun a : List ℕ => (a.sum : ℝ)) List.take_eq_take_min.symm
  calc
    _ ≤ ∑ i : Fin ν, ((P i).sum : ℝ) := Finset.sum_le_sum fun i _ => (hpiece i).2.trans_eq (hZ i)
    _ = ((gaps.take A).sum : ℝ) := by
      rw [← Nat.cast_sum,← pairGapPieces_flatten gaps A hν]
      exact congrArg (fun n : ℕ => (n : ℝ)) (sum_ofFn_flatten P).symm

/-- Complete marked cells consume no more units than their respective pieces. -/
theorem pairPieceMarkedWidth_bounds {N v : ℕ} (hv : 0 < v) (ω : PairPieceOutcome N v) :
    0 ≤ pairPieceMarkedWidth N v ω ∧ pairPieceMarkedWidth N v ω ≤ N := by
  unfold pairPieceMarkedWidth
  refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity,?_⟩
  calc
    _ ≤ ∑ _ : phaseWindowStarts N v ω.1.val, (v : ℝ) :=
      Finset.sum_le_sum fun _ _ => by split_ifs; exacts [le_rfl,Nat.cast_nonneg v]
    _ = ∑ x ∈ phaseWindowStarts N v ω.1.val, windowZeroCount (fun _ => 1) x v := by
      calc
        _ = ∑ _ ∈ phaseWindowStarts N v ω.1.val, (v : ℝ) :=
          Finset.sum_coe_sort (phaseWindowStarts N v ω.1.val) (fun _ : ℕ => (v : ℝ))
        _ = _ := by simp [windowZeroCount]
    _ ≤ (N : ℝ) := by
      simpa [windowZeroCount] using
        phaseCells_zeroMass_le (fun _ => (1 : ℝ)) (fun _ => zero_le_one) 0 N hv ω.1.isLt

theorem pairPrefixMarkedWidth_bounds (gaps : List ℕ) {A ν v : ℕ}
    (hA : A ≤ gaps.length) (hν : 0 < ν) (hv : 0 < v) (ω : PairPrefixMarkOutcome gaps A ν v) :
    0 ≤ pairPrefixMarkedWidth gaps A ν v ω ∧ pairPrefixMarkedWidth gaps A ν v ω ≤ A := by
  unfold pairPrefixMarkedWidth
  refine ⟨Finset.sum_nonneg fun i _ => (pairPieceMarkedWidth_bounds hv (ω i)).1,?_⟩
  calc
    _ ≤ ∑ i : Fin ν, ((pairGapPiece gaps A ν i.val).length : ℝ) :=
      Finset.sum_le_sum fun i _ => (pairPieceMarkedWidth_bounds hv (ω i)).2
    _ = (A : ℝ) := by
      simp only [pairGapPiece_length gaps hA,Fin.isLt,← Nat.cast_sum,pairPieceWidth_sum A hν]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
