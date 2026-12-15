import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagFrames

/-! Spanning of globally orthonormal flag frames. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators

/-- A globally orthonormal concatenation spans the full transmit space once
its cardinality equals the ambient dimension. -/
theorem flag_transmit_frame_span_of_card {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (flagInputWidth p q t.val) → Fin M → ℂ)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hΨ : ∀ i t a b, ∑ x, star (Ψ i t a x) * Ψ i t b x = if a = b then (1 : ℂ) else 0)
    (hcard : Fintype.card (layerFrameIndex (flagInputWidth p q) L) = M)
    (i : Fin K) :
    Submodule.span ℂ (Set.range (fun a : layerFrameIndex (flagInputWidth p q) L => Ψ i a.1 a.2)) = ⊤ := by
  classical
  let E : (Fin M → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin M) := (WithLp.linearEquiv 2 ℂ _).symm
  let v := fun a : layerFrameIndex (flagInputWidth p q) L => Ψ i a.1 a.2
  have ho : Orthonormal ℂ (E ∘ v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hh := flag_transmit_frame_orthonormal F Ψ hmΨ hΨ i a b
    have he : inner ℂ (E (v a)) (E (v b)) = ∑ x, star (v a x) * v b x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    exact he.trans hh
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp E.toLinearMap ho.linearIndependent
  apply hl.span_eq_top_of_card_eq_finrank'
  simpa using hcard

open Lean in
run_cmd do
  for decl in #[``flag_transmit_frame_span_of_card] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
