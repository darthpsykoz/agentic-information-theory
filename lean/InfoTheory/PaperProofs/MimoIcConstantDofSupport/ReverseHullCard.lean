import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagFrameSpanning

/-! The total flag-frame dimension telescopes along the complete hull. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical ENNReal NNReal BigOperators

theorem reverse_hull_frame_card {M N L : ℕ} (v : ℕ → DimensionPair M N)
    (hstart : (v 0).1.val = 0) (hend : (v L).1.val = M)
    (hx : ∀ i < L, (v i).1.val ≤ (v (i+1)).1.val) :
    Fintype.card (layerFrameIndex (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v)) L) = M := by
  classical
  let u := flagInputWidth (reverseHullLower L v) (reverseHullUpper L v)
  have hrev : (∑ t : Fin L, (u t.val : ℤ)) =
      ∑ i : Fin L, (((v (i.val+1)).1.val : ℤ) - (v i.val).1.val) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro t
    have hi : L - 1 - t.val < L := by have := t.isLt; omega
    have hn : L - t.val = (L - 1 - t.val) + 1 := by have := t.isLt; omega
    change (((v (L-t.val)).1.val - (v (L-1-t.val)).1.val : ℕ) : ℤ) = _
    rw [Int.natCast_sub (by rw [hn]; exact hx _ hi)]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [hn]
    have hr : L - (t.val + 1) = L - 1 - t.val := by omega
    rw [hr]
  have htelescope : (∑ i : Fin L, (((v (i.val+1)).1.val : ℤ) - (v i.val).1.val)) = M := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (((v (i+1)).1.val : ℤ) - (v i).1.val))]
    simpa only [hstart,hend,Nat.cast_zero,sub_zero] using
      (Finset.sum_range_sub (fun i => ((v i).1.val : ℤ)) L)
  have hc : ((Fintype.card (layerFrameIndex u L) : ℕ) : ℤ) = M := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Nat.cast_sum]
    exact hrev.trans htelescope
  exact_mod_cast hc

open Lean in
run_cmd do
  for decl in #[``reverse_hull_frame_card] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
