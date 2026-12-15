import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeGridVertices

/-! Attainable grid vertices and their ordered enumeration. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

theorem envelope_grid_breakpoint_attainable {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    (z : ℕ) (hz : z ∈ envelopeGridBreakpoints K M N) :
    ∃ p : DimensionPair M N, Attainable K M N p ∧ p.1.val = z ∧
      (p.2.val : ℝ) = envelope K M N z := by
  obtain ⟨_, hcases⟩ := Finset.mem_filter.mp hz
  rcases hcases with hzero | hfull | hchange
  · subst z
    refine ⟨origin M N, attainable_origin K M N, rfl, ?_⟩
    have h := (envelope_monotone_endpoints (N := N) hK hM).2.1
    simpa [origin] using h.symm
  · subst z
    let q : DimensionPair M N := (Fin.last M, ⟨min N ((K-1)*M), by omega⟩)
    refine ⟨q, (attainable_fullTransmit_iff (by omega) q.2).mpr le_rfl, rfl, ?_⟩
    have h := (envelope_monotone_endpoints (N := N) hK hM).2.2
    simpa [q] using h.symm
  · obtain ⟨hz0,hzM,hs⟩ := hchange
    have he : z-1+1 = z := by omega
    have ht : z-1+2 ≤ M := by omega
    obtain ⟨p,hp,hpx,hpy⟩ := envelope_strict_unit_change_attainable (N := N) hK hM (z-1) ht (by simpa [he] using hs)
    exact ⟨p,hp,by simpa [he] using hpx,by simpa [he] using hpy⟩

/-- The attainable breakpoints can be listed in increasing order, with no
strict envelope slope change between consecutive entries. -/
theorem envelope_ordered_grid_vertices {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) :
    ∃ L : ℕ, ∃ v : ℕ → DimensionPair M N, 0 < L ∧
      v 0 = origin M N ∧
      v L = (Fin.last M, ⟨min N ((K-1)*M), by omega⟩) ∧
      (∀ i ≤ L, (v i).1.val ∈ envelopeGridBreakpoints K M N) ∧
      (∀ i ≤ L, Attainable K M N (v i)) ∧
      (∀ i ≤ L, envelope K M N (v i).1.val = (v i).2.val) ∧
      (∀ i < L, (v i).1 < (v (i+1)).1) ∧
      (∀ i < L, ∀ z ∈ envelopeGridBreakpoints K M N,
        (v i).1.val < z → z < (v (i+1)).1.val → False) := by
  classical
  obtain ⟨L,x,hL,hx0,hxL,hmem,hmono,hgap⟩ := finite_breakpoints_enumerate M hM
    (envelopeGridBreakpoints K M N) (envelopeGridBreakpoints_endpoints K M N).1
    (envelopeGridBreakpoints_endpoints K M N).2 (fun _ => envelopeGridBreakpoints_bound)
  have hex (i : ℕ) (hi : i ≤ L) := envelope_grid_breakpoint_attainable hK hM (x i) (hmem i hi)
  let v (i : ℕ) : DimensionPair M N := if hi : i ≤ L then (hex i hi).choose else origin M N
  have hv (i : ℕ) (hi : i ≤ L) : Attainable K M N (v i) ∧ (v i).1.val = x i ∧
      ((v i).2.val : ℝ) = envelope K M N (x i) := by
    simpa only [v,dite_eq_left hi] using (hex i hi).choose_spec
  refine ⟨L,v,hL,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := hv 0 (by omega)
    apply Prod.ext <;> apply Fin.ext
    · simpa [hx0,origin] using h.2.1
    · have hh := (envelope_monotone_endpoints (N := N) hK hM).2.1
      have he : ((v 0).2.val : ℝ) = 0 := by simpa [hx0,hh] using h.2.2
      change (v 0).2.val = 0
      exact_mod_cast he
  · have h := hv L le_rfl
    apply Prod.ext <;> apply Fin.ext
    · simpa [hxL] using h.2.1
    · have hh := (envelope_monotone_endpoints (N := N) hK hM).2.2
      have he : ((v L).2.val : ℝ) = min N ((K-1)*M) := by simpa [hxL,hh] using h.2.2
      exact_mod_cast he
  · intro i hi
    rw [(hv i hi).2.1]
    exact hmem i hi
  · exact fun i hi => (hv i hi).1
  · intro i hi
    have hh := (hv i hi).2
    rw [hh.1]
    exact hh.2.symm
  · intro i hi
    have h := hmono i hi
    rw [← (hv i (by omega)).2.1, ← (hv (i+1) (by omega)).2.1] at h
    exact h
  · intro i hi z hz hleft hright
    apply hgap i hi z hz
    · simpa [(hv i (by omega)).2.1] using hleft
    · simpa [(hv (i+1) (by omega)).2.1] using hright

open Lean in
run_cmd do
  for decl in #[``envelope_grid_breakpoint_attainable, ``envelope_ordered_grid_vertices] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
