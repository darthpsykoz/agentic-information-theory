import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrameComplement
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators

def receiveFullFrame {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ) :
    (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) → Fin N → ℂ :=
  Sum.elim (fun a => Φ j a.1 a.2) B

/-- Appending an orthonormal complement to all receive layers gives a full
orthonormal family with exactly N complex vectors. -/
theorem receive_full_frame_orthonormal {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (j : Fin K) :
    let d := Fintype.card (layerFrameIndex (flagOutputWidth p q) L)
    ∃ B : Fin (N-d) → Fin N → ℂ,
      Fintype.card (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N-d)) = N ∧
      ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z =
        if a = b then (1 : ℂ) else 0 := by
  obtain ⟨hle,B,hB,hperp,_⟩ := receive_frame_complement F Φ hmΦ hΦ j
  refine ⟨B,?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  · intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => simpa [receiveFullFrame] using flag_receive_frame_orthonormal F Φ hmΦ hΦ j a b
      | inr b =>
        have hh := congrArg star (hperp b a)
        simpa only [receiveFullFrame, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, if_false,
          star_sum, star_mul, star_star, star_zero, mul_comm] using hh
    | inr a =>
      cases b with
      | inl b => simpa [receiveFullFrame] using hperp a b
      | inr b => simpa [receiveFullFrame] using hB a b
open Lean in
run_cmd do
  for decl in #[``receive_full_frame_orthonormal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
