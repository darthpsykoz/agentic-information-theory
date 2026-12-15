import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagFrames
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators

theorem flag_receive_layers_orthogonal {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (j : Fin K) (t v : Fin L) (htv : t < v)
    (a : Fin (flagOutputWidth p q t.val)) (b : Fin (flagOutputWidth p q v.val)) :
    ∑ x, star (Φ j t a x) * Φ j v b x = 0 := by
  apply layer_frame_lower_orthogonal _ _ _ (hmΦ j t) a
  apply (F.later_included t v htv).2 j
  exact Configuration.orthogonalLayer_le _ _ (hmΦ j v b)

/-- The concatenated receive-layer frames are globally orthonormal. -/
theorem flag_receive_frame_orthonormal {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hΦ : ∀ j t a b, ∑ x, star (Φ j t a x) * Φ j t b x = if a = b then (1 : ℂ) else 0)
    (j : Fin K) (a b : layerFrameIndex (flagOutputWidth p q) L) :
    ∑ x, star (Φ j a.1 a.2 x) * Φ j b.1 b.2 x = if a = b then (1 : ℂ) else 0 := by
  rcases a with ⟨t,a⟩
  rcases b with ⟨v,b⟩
  by_cases he : t = v
  · subst v
    simpa using hΦ j t a b
  · have hne : (⟨t,a⟩ : layerFrameIndex (flagOutputWidth p q) L) ≠ ⟨v,b⟩ := by
      intro h
      exact he (congrArg Sigma.fst h)
    rw [if_neg hne]
    rcases lt_or_gt_of_ne he with htv | hvt
    · exact flag_receive_layers_orthogonal F Φ hmΦ j t v htv a b
    · have hh := flag_receive_layers_orthogonal F Φ hmΦ j v t hvt b a
      have hs := congrArg star hh
      simpa only [star_sum, star_mul, star_star, star_zero, mul_comm] using hs

open Lean in
run_cmd do
  for decl in #[``flag_receive_layers_orthogonal, ``flag_receive_frame_orthonormal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
