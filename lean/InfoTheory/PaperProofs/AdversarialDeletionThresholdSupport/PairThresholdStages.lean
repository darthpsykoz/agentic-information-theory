import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairRegularSignature
import Mathlib.Data.Rat.Encodable

/-! The fixed exhaustive rational threshold stages in the two-ended theorem. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Enumerate all rational thresholds at least one, starting with one. -/
noncomputable def pairThresholdAt : ℕ → {q : ℚ // 1≤q}
  | 0 => ⟨1,le_rfl⟩
  | j+1 => (Encodable.decode (α := {q : ℚ // 1≤q}) j).getD ⟨1,le_rfl⟩

/-- The first `l` thresholds, as a finite set. -/
noncomputable def pairThresholdRationals (l : ℕ) : Finset ℚ :=
  (Finset.range l).image fun j => (pairThresholdAt j).val

/-- Real-valued copy of the stage's rational thresholds. -/
noncomputable def pairThresholdReals (l : ℕ) : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' (pairThresholdRationals l : Set ℚ)

theorem pairThresholdRationals_card (l : ℕ) : (pairThresholdRationals l).card ≤ l := by
  unfold pairThresholdRationals
  exact Finset.card_image_le.trans_eq (Finset.card_range l)

theorem pairThresholdRationals_pos (l : ℕ) (q : ℚ) (hq : q∈pairThresholdRationals l) : 0<q := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  exact zero_lt_one.trans_le (pairThresholdAt i).property

theorem pairThresholdReals_one {l : ℕ} (hl : 0<l) : (1 : ℝ) ∈ pairThresholdReals l := by
  refine ⟨1,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hl,rfl⟩,Rat.cast_one⟩

theorem pairThresholdReals_eventual (q : ℚ) (hq : 1≤q) :
    ∃ s : ℕ, ∀ l ≥ s, (q : ℝ) ∈ pairThresholdReals l := by
  let v : {q : ℚ // 1≤q} := ⟨q,hq⟩
  let i := Encodable.encode v+1
  refine ⟨i+1,fun l hl => ⟨q,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩,rfl⟩⟩
  simp [i,pairThresholdAt,Encodable.encodek,v]

/-- Each stage has exactly the `Fin l` presentation used for deficit digits.
Repeated presentations of a rational do not change the set of thresholds. -/
theorem pairThresholdReals_mem_iff (l : ℕ) (c : ℝ) :
    c ∈ pairThresholdReals l ↔ ∃ j : Fin l, ((pairThresholdAt j.val).val : ℝ)=c := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩,rfl⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
