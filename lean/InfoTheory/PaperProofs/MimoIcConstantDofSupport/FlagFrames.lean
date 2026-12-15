import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFlag

/-! Cross-layer orthogonality for frames adapted to a nested flag. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators

/-- Frame vectors belonging to distinct transmit layers are orthogonal. -/
theorem flag_transmit_layers_orthogonal {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (flagInputWidth p q t.val) → Fin M → ℂ)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (i : Fin K) (t v : Fin L) (htv : t < v)
    (a : Fin (flagInputWidth p q t.val)) (b : Fin (flagInputWidth p q v.val)) :
    ∑ x, star (Ψ i t a x) * Ψ i v b x = 0 := by
  apply layer_frame_lower_orthogonal _ _ _ (hmΨ i t) a
  apply (F.later_included t v htv).1 i
  exact Configuration.orthogonalLayer_le _ _ (hmΨ i v b)

/-- Concatenating the orthonormal transmit frames of the ordered layers is
itself orthonormal, including empty layer blocks. -/
theorem flag_transmit_frame_orthonormal {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (flagInputWidth p q t.val) → Fin M → ℂ)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hΨ : ∀ i t a b, ∑ x, star (Ψ i t a x) * Ψ i t b x = if a = b then (1 : ℂ) else 0)
    (i : Fin K) (a b : layerFrameIndex (flagInputWidth p q) L) :
    ∑ x, star (Ψ i a.1 a.2 x) * Ψ i b.1 b.2 x = if a = b then (1 : ℂ) else 0 := by
  classical
  rcases a with ⟨t,a⟩
  rcases b with ⟨v,b⟩
  by_cases he : t = v
  · subst v
    simpa using hΨ i t a b
  · have hne : (⟨t,a⟩ : layerFrameIndex (flagInputWidth p q) L) ≠ ⟨v,b⟩ := by
      intro h
      exact he (congrArg Sigma.fst h)
    rw [if_neg hne]
    rcases lt_or_gt_of_ne he with htv | hvt
    · exact flag_transmit_layers_orthogonal F Ψ hmΨ i t v htv a b
    · have hh := flag_transmit_layers_orthogonal F Ψ hmΨ i v t hvt b a
      have hs := congrArg star hh
      simpa only [star_sum, star_mul, star_star, star_zero, mul_comm] using hs

open Lean in
run_cmd do
  for decl in #[``flag_transmit_layers_orthogonal, ``flag_transmit_frame_orthonormal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
