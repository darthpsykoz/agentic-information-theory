import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConverseCodeNormalization
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDichotomy

/-! A uniform finite-slack version of the greedy converse. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset Filter Configuration
open scoped Classical Topology

/-- The normalized converse is stable under a common error ε, with a
constant depending only on the layer datum. -/
theorem Layers.converse_quantitative {K M N L : ℕ} {p : ℕ → DimensionPair M N}
    (h : Layers K L p) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D ε : ℝ) (z : ℕ → ℝ), 0 ≤ ε →
      (∀ i < L, -ε ≤ z i ∧ z i ≤ layerWidth p i+ε) →
      D ≤ (∑ i ∈ range L, z i)+ε →
      D + (∑ i ∈ range L, layerCost p i*z i) ≤ N+ε →
      D ≤ envelopeDoF K M N + B*ε := by
  let d := envelopeDoF K M N
  have hd : d ∈ Set.Icc 0 (M : ℝ) := (envelope_crossing_bounds hK hM hN).2.2.1.1.1
  by_cases hfull : d = M
  · refine ⟨(L : ℝ)+1,by positivity,?_⟩
    intro D ε z hε hz hu hv
    have hh := sum_le_sum (s := range L) (fun i hi => (hz i (mem_range.mp hi)).2)
    simp only [layerWidth, sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul] at hh
    rw [show layerX p 0 = 0 by simp [layerX,h.start,origin],
      show layerX p L = M by simp [layerX,h.finish]] at hh
    change D ≤ d + ((L : ℝ)+1)*ε
    rw [hfull]
    linarith
  · have hlt : d < M := lt_of_le_of_ne hd.2 hfull
    have heq : d + envelope K M N d = N := envelopeDoF_crossing_eq hK hM hN hlt
    obtain ⟨s,C,hs,hC,hcost⟩ := h.support hK hM hd
    refine ⟨C+s+1, by positivity, ?_⟩
    intro D ε z hε hz hu hv
    have hh := hcost z ε hε hz
    by_cases hDd : D ≤ d
    · exact hDd.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hε))
    · have hpos : 0 ≤ s*(D-d) := mul_nonneg hs (sub_nonneg.mpr (le_of_not_ge hDd))
      have hm := mul_le_mul_of_nonneg_left hu hs
      nlinarith

open Lean in
run_cmd do
  for decl in #[``Layers.converse_quantitative] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
