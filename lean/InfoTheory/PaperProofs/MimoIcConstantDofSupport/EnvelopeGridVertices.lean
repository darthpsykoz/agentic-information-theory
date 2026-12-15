import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FiniteBreakpointOrder

/-! Finite integer-grid vertices of the convex dimension envelope. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

/-- Endpoints and all strict integer slope changes of the envelope. -/
def envelopeGridBreakpoints (K M N : ℕ) : Finset ℕ :=
  (Finset.range (M+1)).filter fun x =>
    x = 0 ∨ x = M ∨ (0 < x ∧ x < M ∧ envelopeUnitSlope K M N (x-1) < envelopeUnitSlope K M N x)

theorem envelopeGridBreakpoints_endpoints (K M N : ℕ) :
    0 ∈ envelopeGridBreakpoints K M N ∧ M ∈ envelopeGridBreakpoints K M N := by
  simp [envelopeGridBreakpoints]

theorem envelopeGridBreakpoints_bound {K M N x : ℕ} (hx : x ∈ envelopeGridBreakpoints K M N) : x ≤ M := by
  have hh := (Finset.mem_filter.mp hx).1
  simp only [Finset.mem_range] at hh
  omega

/-- Absence of a strict change on an integer interval forces all unit
slopes there to coincide. -/
theorem envelopeUnitSlope_eq_of_no_breakpoint {K M N : ℕ} (hM : 0 < M)
    (a b : ℕ) (hab : a < b) (hb : b ≤ M)
    (hgap : ∀ z ∈ envelopeGridBreakpoints K M N, a < z → z < b → False)
    (i : ℕ) (hai : a ≤ i) (hib : i < b) :
    envelopeUnitSlope K M N i = envelopeUnitSlope K M N a := by
  induction i with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ i ih =>
    by_cases he : a = i+1
    · subst a; rfl
    · have hai' : a ≤ i := by omega
      have hib' : i < b := by omega
      have hprev := ih hai' hib'
      have hmono := envelope_unit_slope_mono (K := K) (N := N) hM i (by omega)
      have hn : ¬ envelopeUnitSlope K M N i < envelopeUnitSlope K M N (i+1) := by
        intro hlt
        have hm : i+1 ∈ envelopeGridBreakpoints K M N := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)⟩
          simpa using hlt
        exact hgap (i+1) hm (by omega) (by omega)
      have heq : envelopeUnitSlope K M N (i+1) = envelopeUnitSlope K M N i :=
        le_antisymm (le_of_not_gt hn) hmono
      exact heq.trans hprev

open Lean in
run_cmd do
  for decl in #[``envelopeGridBreakpoints_endpoints, ``envelopeGridBreakpoints_bound,
      ``envelopeUnitSlope_eq_of_no_breakpoint] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
