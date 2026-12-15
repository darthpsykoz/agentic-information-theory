import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeConfigurationRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDichotomy

/-! Assembly of generic vertex and edge achievability. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Module Filter Configuration
open scoped Classical Topology
set_option synthInstance.maxSize 256
variable {K M N : ℕ}

/-- The physical matrix map and the configuration-space cross map coincide. -/
theorem crossMaps_eq_vertexCrossMap (Hc : CrossArray K M N) (i j : Fin K) (h : i ≠ j) :
    crossMaps Hc j i = vertexCrossMap Hc j i h := by
  ext x t
  simp [crossMaps, vertexCrossMap, h.symm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Every configuration inclusion holds for the physical cross-link map. -/
theorem configuration_physical (Hc : CrossArray K M N) (C : Configuration (crossMaps Hc))
    (i j : Fin K) (h : i ≠ j) : (C.V i).map (vertexCrossMap Hc j i h) ≤ C.W j := by
  rw [← crossMaps_eq_vertexCrossMap Hc i j h]
  exact C.feasible i j h

/-- Proposition 2: for fixed generic cross links, almost every direct-link
array achieves every symmetric rate below the envelope crossing. -/
theorem generic_achievability (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (Hc : CrossArray K M N) (hgeneric : crossMaps Hc ∉ exceptionalCrossLinks K M N)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P
        (envelopeDoF K M N - ε) := by
  rcases envelope_crossing_dichotomy hK hM hN Hc hgeneric with hv | he
  · obtain ⟨p,hp,hd,hpN⟩ := hv
    simpa [hd] using vertex_attainable_rate Hc p hp hpN
  · obtain ⟨C,D,p,z,θ,hC,hD,hCD,hx,hy,hθ0,hθ1,hm,hd⟩ := he
    let a := p.1.val
    let b := p.2.val
    let u := z.1.val-p.1.val
    let v := z.2.val-p.2.val
    have hu : 0 < u := by dsimp [u]; omega
    have hbv : b+v ≤ N := by
      dsimp [b,v]
      have hz := z.2.isLt
      omega
    have hVu (i : Fin K) : finrank ℂ (D.V i) = a+u := by
      rw [hD.1 i]
      dsimp [a,u]
      omega
    have hWu (j : Fin K) : finrank ℂ (D.W j) = b+v := by
      rw [hD.2 j]
      dsimp [b,v]
      omega
    have hCvl (i : Fin K) : finrank ℂ (C.V i) = a := hC.1 i
    have hCwl (j : Fin K) : finrank ℂ (C.W j) = b := hC.2 j
    have hCrossC : ∀ i j (h : i ≠ j), (C.V i).map (vertexCrossMap Hc j i h) ≤ C.W j :=
      configuration_physical Hc C
    have hCrossD : ∀ i j (h : i ≠ j), (D.V i).map (vertexCrossMap Hc j i h) ≤ D.W j :=
      configuration_physical Hc D
    have hr := edge_configuration_rate Hc C.V D.V C.W D.W hCD.1 hCD.2 hCvl hVu hCwl hWu
      hCrossC hCrossD hu hbv θ hθ0 hθ1 hm hoch fengS fengV
    simpa [hd,a,u] using hr

open Lean in
run_cmd do
  for decl in #[``crossMaps_eq_vertexCrossMap, ``configuration_physical, ``generic_achievability] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
