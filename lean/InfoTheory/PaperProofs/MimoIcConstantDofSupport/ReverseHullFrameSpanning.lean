import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullCard
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators

/-- Layer frames on a complete hull flag span the full transmit space. -/
theorem reverse_hull_transmit_frame_span {K M N L : ℕ} {H : CrossLink K M N}
    (v : ℕ → DimensionPair M N)
    (F : TopFirstEdgeFlag (L := L) H (reverseHullLower L v) (reverseHullUpper L v))
    (hstart : (v 0).1.val = 0) (hend : (v L).1.val = M)
    (hx : ∀ i < L, (v i).1.val ≤ (v (i+1)).1.val)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L,
      Fin (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v) t.val) → Fin M → ℂ)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hΨ : ∀ i t a b, ∑ x, star (Ψ i t a x) * Ψ i t b x = if a = b then (1 : ℂ) else 0)
    (i : Fin K) :
    Submodule.span ℂ (Set.range (fun a : layerFrameIndex
      (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v)) L => Ψ i a.1 a.2)) = ⊤ :=
  flag_transmit_frame_span_of_card F Ψ hmΨ hΨ (reverse_hull_frame_card v hstart hend hx) i

open Lean in
run_cmd do
  for decl in #[``reverse_hull_transmit_frame_span] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
