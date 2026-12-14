import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.HallTables
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.Schemes

/-! Counting for unordered labeled compression on the shattered Boolean cube. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

/-- The first assertion of Proposition 2(b). An arbitrary full binary labeling
is transmitted using (b) bits and no retained points. -/
theorem cube_pure_side_bits (b : ℕ) :
    AdmitsCompression (Set.univ : Set (Word b)) 0 b := by
  classical
  let index : Word b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun _ j => index.symm j, ?_⟩
  intro S _
  let y : Word b := fun x => if hx : x ∈ S.points then S.label ⟨x, hx⟩ else false
  let T : Sample (Fin b) := ⟨∅, fun _ => false⟩
  refine ⟨⟨T, by simp [T]⟩, index y, ⟨by simp [T], ?_⟩, ?_⟩
  · intro x
    exact (Finset.notMem_empty x.val x.2).elim
  · intro x
    simp [y, x.2]

/-- The exact counting bound for every zero-side-bits scheme on the shattered cube. -/
theorem cube_zero_side_bits_count {b k : ℕ}
    (h : AdmitsCompression (Set.univ : Set (Word b)) k 0) :
    2 ^ b ≤ ∑ i ∈ Finset.range (k + 1), b.choose i * 2 ^ i := by
  classical
  obtain ⟨decode, hd⟩ := h
  let full : Word b → Sample (Fin b) := fun y => ⟨Finset.univ, fun x => y x⟩
  have hfull (y : Word b) : ∃ c ∈ (Set.univ : Set (Word b)), Consistent c (full y) :=
    ⟨y, Set.mem_univ _, fun _ => rfl⟩
  let select (y : Word b) : {T : Sample (Fin b) // T.points.card ≤ k} :=
    Classical.choose (hd (full y) (hfull y))
  have hselect (y : Word b) : Consistent (decode (select y) 0) (full y) := by
    obtain ⟨j, _, hc⟩ := Classical.choose_spec (hd (full y) (hfull y))
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    simpa only [select, hj] using hc
  let retained : Word b → TableInput b k 0 := fun y =>
    (⟨⟨(select y).val.points, (select y).2⟩, (select y).val.label⟩, 0)
  let recover : TableInput b k 0 → {T : Sample (Fin b) // T.points.card ≤ k} :=
    fun u => ⟨⟨u.1.1.val, u.1.2⟩, u.1.1.2⟩
  have hinj : Function.Injective retained := by
    intro y z he
    have hsame : select y = select z := congrArg recover he
    funext x
    exact ((hselect y) ⟨x, Finset.mem_univ x⟩).symm.trans
      (hsame.symm ▸ (hselect z) ⟨x, Finset.mem_univ x⟩)
  have hc := Fintype.card_le_of_injective retained hinj
  rw [table_input_card] at hc
  simpa using hc

end InfoTheory.PaperProofs.SampleCompressionSideBits
