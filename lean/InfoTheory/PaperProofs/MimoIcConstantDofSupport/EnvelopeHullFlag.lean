import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeCompleteHull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GreedyFilling

/-! Joint construction of greedy-filling layers and the generic hull flag. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

theorem envelope_layers_and_hull_flag {K M N : ℕ} {H : CrossLink K M N}
    (hK : 2 ≤ K) (hM : 0 < M) (hH : H ∉ Configuration.exceptionalCrossLinks K M N) :
    ∃ (L : ℕ) (v : ℕ → DimensionPair M N) (C : ℕ → Configuration H),
      Layers K L v ∧
      (∀ i ≤ L, Attainable K M N (v i)) ∧
      (∀ i ≤ L, (C i).Uniform (v i)) ∧
      (∀ i j, i < j → j ≤ L → (C i).Included (C j)) ∧
      (∀ i, (C 0).V i = ⊥ ∧ (C L).V i = ⊤) ∧
      (∀ i ≤ L, ∀ j, (C i).W j = Configuration.interference H (C i).V j) ∧
      (∀ j, (C L).W j = ⨆ i : {i : Fin K // i ≠ j}, LinearMap.range (H j i)) ∧
      ∀ i < L, let s := Configuration.edgeSlope (v i) (v (i+1))
        (C i).Minimizes s ∧ (C (i+1)).Minimizes s ∧
          (C i).functional s = K * (((v i).2.val : ℝ) - s * (v i).1.val) := by
  obtain ⟨L,v,hL,hstart,hend,hAtt,hgraph,hx,hedges,hslopes⟩ :=
    envelope_complete_hull_vertices (N := N) hK hM
  obtain ⟨C,hC⟩ := Configuration.hull_flag hK hM hH v hL hstart hend hgraph hx hedges hslopes
  refine ⟨L,v,C,?_,hAtt,hC⟩
  exact ⟨hL,hstart,congrArg Prod.fst hend,hx,hedges,hslopes⟩

open Lean in
run_cmd do
  for decl in #[``envelope_layers_and_hull_flag] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
