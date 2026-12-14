import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Finset.Card

/-! The finite common-prefix restriction in the deletion rate converse. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- A length-`n` code with at most `L` words above each output obtained by
deleting `t` symbols. -/
def DeletionListDecodable {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (n t L : ℕ) : Prop :=
  (∀ w ∈ C, w.length = n) ∧
    ∀ y : List α, y.length = n - t → (C.filter fun w => y.Sublist w).card ≤ L

/-- Removing a shared prefix preserves the number of words and list decodability
of the suffixes for every deletion budget no larger than the original one. -/
theorem removeCommonPrefix {α : Type*} [DecidableEq α] (C : Finset (List α))
    (head : List α) {m t t' L : ℕ} (ht : t ≤ m) (ht' : t' ≤ t)
    (hC : DeletionListDecodable C (head.length + m) t L)
    (hprefix : ∀ w ∈ C, w.take head.length = head) :
    let D := C.image (List.drop head.length)
    D.card = C.card ∧ DeletionListDecodable D m t' L := by
  let suffix : List α → List α := List.drop head.length
  have hsplit {w : List α} (hw : w ∈ C) : head ++ suffix w = w := by
    simpa [suffix, hprefix w hw] using List.take_append_drop head.length w
  have hinj : Set.InjOn suffix (C : Set (List α)) := by
    intro x hx y hy heq
    rw [← hsplit hx, ← hsplit hy, heq]
  change (C.image suffix).card = C.card ∧ DeletionListDecodable (C.image suffix) m t' L
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    simp [suffix, hC.1 x hx]
  · intro y hy
    let output := head ++ y.take (m - t)
    have hlength : output.length = head.length + m - t := by
      have hmin : min (m - t) y.length = m - t := min_eq_left (by omega)
      simp only [output, List.length_append, List.length_take, hmin]
      omega
    have hincl : ((C.image suffix).filter fun w => y.Sublist w) ⊆
        (C.filter fun w => output.Sublist w).image suffix := by
      intro w hw
      obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
      have htrunc : (y.take (m - t)).Sublist (suffix x) :=
        (List.take_sublist _ _).trans hsub
      have hfull : output.Sublist x := by
        unfold output
        rw [← hsplit hx]
        exact List.Sublist.append (List.Sublist.refl _) htrunc
      exact Finset.mem_image_of_mem suffix (Finset.mem_filter.mpr ⟨hx, hfull⟩)
    exact (Finset.card_le_card hincl).trans
      (Finset.card_image_le.trans (hC.2 output hlength))

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
