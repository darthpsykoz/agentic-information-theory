import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFrameSpanning
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SubspaceFrames

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 800000

/-- A complete reversed hull flag supplies all orthonormal physical layer
frames, including empty layers; the transmit frame spans the entire space. -/
theorem reverse_hull_frames {K M N L : ℕ} {H : CrossLink K M N}
    (v : ℕ → DimensionPair M N)
    (F : TopFirstEdgeFlag (L := L) H (reverseHullLower L v) (reverseHullUpper L v))
    (hstart : (v 0).1.val = 0) (hend : (v L).1.val = M)
    (hx : ∀ i < L, (v i).1.val ≤ (v (i+1)).1.val) :
    ∃ (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v)) L → Fin M → ℂ)
      (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth (reverseHullLower L v) (reverseHullUpper L v) t.val) → Fin N → ℂ),
      (∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0) ∧
      (∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤) ∧
      (∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0) ∧
      (∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i) ∧
      (∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j) := by
  let p := reverseHullLower L v
  let q := reverseHullUpper L v
  have htx (i : Fin K) (t : Fin L) :
      finrank ℂ ((F.lower t).orthogonalTransmit (F.upper t) i) = flagInputWidth p q t.val := by
    rw [Configuration.orthogonalTransmit, Configuration.orthogonalLayer_finrank ((F.included t).1 i),
      (F.upper_uniform t).1 i, (F.lower_uniform t).1 i]
    rfl
  have hrx (j : Fin K) (t : Fin L) :
      finrank ℂ ((F.lower t).orthogonalReceive (F.upper t) j) = flagOutputWidth p q t.val := by
    rw [Configuration.orthogonalReceive, Configuration.orthogonalLayer_finrank ((F.included t).2 j),
      (F.upper_uniform t).2 j, (F.lower_uniform t).2 j]
    rfl
  choose ψ hψ hmψ hsψ using fun i t => exists_subspace_frame ((F.lower t).orthogonalTransmit (F.upper t) i) (htx i t)
  choose φ hφ hmφ hsφ using fun j t => exists_subspace_frame ((F.lower t).orthogonalReceive (F.upper t) j) (hrx j t)
  refine ⟨fun i a => ψ i a.1 a.2, φ, ?_, ?_, hφ, ?_, hmφ⟩
  · intro i a b
    exact flag_transmit_frame_orthonormal F ψ hmψ hψ i a b
  · intro i
    exact reverse_hull_transmit_frame_span v F hstart hend hx ψ hmψ hψ i
  · intro i t a
    exact hmψ i t a

open Lean in
run_cmd do
  for decl in #[``reverse_hull_frames] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
