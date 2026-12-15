import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeVertexList
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.HullFlag

/-! The full strictly sloped convex hull vertex sequence. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators
set_option maxHeartbeats 800000

/-- The complete envelope has finitely many attainable vertices, ordered
from the origin to full transmit dimension, with strictly increasing edge
slopes. This supplies the hypotheses of `Configuration.hull_flag`. -/
theorem envelope_complete_hull_vertices {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) :
    ∃ L : ℕ, ∃ v : ℕ → DimensionPair M N, 0 < L ∧
      v 0 = origin M N ∧
      v L = (Fin.last M, ⟨min N ((K-1)*M), by omega⟩) ∧
      (∀ i ≤ L, Attainable K M N (v i)) ∧
      (∀ i ≤ L, envelope K M N (v i).1.val = (v i).2.val) ∧
      (∀ i < L, (v i).1 < (v (i+1)).1) ∧
      (∀ i < L, ∀ z ∈ Set.Icc ((v i).1.val : ℝ) ((v (i+1)).1.val : ℝ),
        envelope K M N z = (v i).2.val + Configuration.edgeSlope (v i) (v (i+1)) * (z - (v i).1.val)) ∧
      (∀ i, i+1 < L → Configuration.edgeSlope (v i) (v (i+1)) < Configuration.edgeSlope (v (i+1)) (v (i+2))) := by
  obtain ⟨L,v,hL,hstart,hend,hmem,hAtt,hgraph,hx,hgap⟩ := envelope_ordered_grid_vertices (N := N) hK hM
  let x := fun i => (v i).1.val
  have hxlt (i : ℕ) (hi : i < L) : x i < x (i+1) := hx i hi
  have hxbound (i : ℕ) (hi : i ≤ L) : x i ≤ M := envelopeGridBreakpoints_bound (hmem i hi)
  have hrun (i : ℕ) (hi : i < L) (a : ℕ) (ha : x i ≤ a) (hb : a < x (i+1)) :
      envelopeUnitSlope K M N a = envelopeUnitSlope K M N (x i) :=
    envelopeUnitSlope_eq_of_no_breakpoint hM (x i) (x (i+1)) (hxlt i hi) (hxbound (i+1) (by omega))
      (hgap i hi) a ha hb
  have haff (i : ℕ) (hi : i < L) (z : ℝ)
      (hz : z ∈ Set.Icc ((x i : ℕ) : ℝ) ((x (i+1) : ℕ) : ℝ)) :
      envelope K M N z = envelope K M N (x i) + envelopeUnitSlope K M N (x i) * (z - x i) :=
    envelope_affine_of_unit_slope_run hK hM (x i) (x (i+1)) (le_of_lt (hxlt i hi))
      (hxbound (i+1) (by omega)) _ (fun a ha hb => hrun i hi a ha hb) z hz
  have hedge (i : ℕ) (hi : i < L) :
      Configuration.edgeSlope (v i) (v (i+1)) = envelopeUnitSlope K M N (x i) := by
    have hpos : (0 : ℝ) < (x (i+1) : ℝ) - x i := sub_pos.mpr (by exact_mod_cast hxlt i hi)
    have hh := haff i hi (x (i+1)) ⟨by exact_mod_cast le_of_lt (hxlt i hi), le_rfl⟩
    change envelope K M N (v (i+1)).1.val = envelope K M N (v i).1.val +
      envelopeUnitSlope K M N (x i) * ((x (i+1) : ℝ)-x i) at hh
    rw [hgraph i (by omega), hgraph (i+1) (by omega)] at hh
    unfold Configuration.edgeSlope
    apply (div_eq_iff hpos.ne').2
    change ((v (i+1)).2.val : ℝ) - (v i).2.val = _
    linarith
  refine ⟨L,v,hL,hstart,hend,hAtt,hgraph,hx,?_,?_⟩
  · intro i hi z hz
    have hh := haff i hi z hz
    rw [hgraph i (by omega), ← hedge i hi] at hh
    exact hh
  · intro i hi
    have ha : x i < x (i+1) := hxlt i (by omega)
    have hb : x (i+1) < x (i+2) := hxlt (i+1) hi
    have hlast : x (i+2) ≤ M := hxbound (i+2) (by omega)
    have hmid : x (i+1) ∈ envelopeGridBreakpoints K M N := hmem (i+1) (by omega)
    have hm0 : x (i+1) ≠ 0 := by omega
    have hmM : x (i+1) ≠ M := by omega
    have hchange : envelopeUnitSlope K M N (x (i+1)-1) < envelopeUnitSlope K M N (x (i+1)) := by
      have hcases := (Finset.mem_filter.mp hmid).2
      rcases hcases with h0 | hM' | hh
      · exact (hm0 h0).elim
      · exact (hmM hM').elim
      · exact hh.2.2
    have hprev := hrun i (by omega) (x (i+1)-1) (by omega) (by omega)
    rw [hedge i (by omega), hedge (i+1) hi]
    rw [← hprev]
    exact hchange

open Lean in
run_cmd do
  for decl in #[``envelope_complete_hull_vertices] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
