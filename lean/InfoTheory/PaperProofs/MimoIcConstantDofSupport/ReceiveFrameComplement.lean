import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagReceiveFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SubspaceFrames
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 800000

/-- A globally orthonormal unequal-layer receive frame has an orthonormal
complement whose size is the remaining complex dimension. -/
theorem receive_frame_complement {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (j : Fin K) :
    let d := Fintype.card (layerFrameIndex (flagOutputWidth p q) L)
    d ≤ N ∧ ∃ B : Fin (N-d) → Fin N → ℂ,
      (∀ a b, ∑ z, star (B a z) * B b z = if a = b then (1 : ℂ) else 0) ∧
      (∀ a (b : layerFrameIndex (flagOutputWidth p q) L), ∑ z, star (B a z) * Φ j b.1 b.2 z = 0) ∧
      (∀ y, y ∈ Submodule.span ℂ (Set.range B) ↔
        ∀ w ∈ Submodule.span ℂ (Set.range (fun a : layerFrameIndex (flagOutputWidth p q) L => Φ j a.1 a.2)),
          ∑ z, star (y z) * w z = 0) := by
  let I := layerFrameIndex (flagOutputWidth p q) L
  let f : I → Fin N → ℂ := fun a => Φ j a.1 a.2
  let V := Submodule.span ℂ (Set.range f)
  let e : (Fin N → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N) := (WithLp.linearEquiv 2 ℂ _).symm
  have ho : Orthonormal ℂ (e ∘ f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hh := flag_receive_frame_orthonormal F Φ hmΦ hΦ j a b
    have he : inner ℂ (e (f a)) (e (f b)) = ∑ x, star (f a x) * f b x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    exact he.trans hh
  have hl : LinearIndependent ℂ f := LinearIndependent.of_comp e.toLinearMap ho.linearIndependent
  have hdim : finrank ℂ V = Fintype.card I := by
    exact finrank_span_eq_card hl
  have hle : Fintype.card I ≤ N := by
    rw [← hdim]
    simpa using Submodule.finrank_le V
  obtain ⟨B,hB,hperp,hspan⟩ := exists_receive_frame V hdim
  refine ⟨hle,B,hB,?_,hspan⟩
  intro a b
  exact hperp (f b) (Submodule.subset_span ⟨b,rfl⟩) a

open Lean in
run_cmd do
  for decl in #[``receive_frame_complement] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
