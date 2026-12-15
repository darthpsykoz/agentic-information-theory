import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EffectiveProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Transmit and receive frames in antenna coordinates for Proposition 2. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Module

variable {M N d b : ℕ}

private def antennaCoordinates (M : ℕ) : (Fin M → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
  (WithLp.linearEquiv 2 ℂ (Fin M → ℂ)).symm

private theorem antenna_inner (x y : Fin M → ℂ) :
    inner ℂ (antennaCoordinates M x) (antennaCoordinates M y) = ∑ u, star (x u) * y u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- A complex subspace of antennas has an orthonormal spanning frame
indexed by its specified dimension, including dimension zero. -/
theorem exists_subspace_frame (V : Submodule ℂ (Fin M → ℂ)) (hV : finrank ℂ V = d) :
    ∃ Ψ : Fin d → Fin M → ℂ,
      (∀ i k, ∑ u, star (Ψ i u) * Ψ k u = if i = k then (1 : ℂ) else 0) ∧
      (∀ i, Ψ i ∈ V) ∧ Submodule.span ℂ (Set.range Ψ) = V := by
  let e := antennaCoordinates M
  let U := V.map e.toLinearMap
  have hU : finrank ℂ U = d := (e.finrank_map_eq V).trans hV
  let B := (stdOrthonormalBasis ℂ U).reindex (finCongr hU)
  let A := B.toBasis.map (e.submoduleMap V).symm
  let Ψ := V.subtype ∘ A
  refine ⟨Ψ, ?_, fun i => (A i).property, ?_⟩
  · intro i k
    rw [← antenna_inner]
    have h (l : Fin d) : antennaCoordinates M (Ψ l) = (B l : EuclideanSpace ℂ (Fin M)) := by
      exact congrArg Subtype.val ((e.submoduleMap V).apply_symm_apply (B l))
    rw [h i, h k]
    exact B.inner_eq_ite i k
  · unfold Ψ
    rw [Set.range_comp, ← Submodule.map_span, A.span_eq, Submodule.map_top, V.range_subtype]

/-- Synthesis uses only complex linear combinations of the chosen vectors. -/
theorem synthesize_mem (V : Submodule ℂ (Fin M → ℂ)) (Ψ : Fin d → Fin M → ℂ)
    (hΨ : ∀ i, Ψ i ∈ V) (x : Fin (d*2) → ℝ) : synthesize Ψ x ∈ V := by
  have he : synthesize Ψ x = ∑ i, projectionComplexVector x i • Ψ i := by
    funext u
    simp only [synthesize, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he]
  exact V.sum_mem (fun i _ => V.smul_mem _ (hΨ i))

/-- An orthonormal receive frame spans the entire orthogonal complement
and annihilates every vector in the interference subspace. -/
theorem exists_receive_frame (W : Submodule ℂ (Fin N → ℂ)) (hW : finrank ℂ W = b) :
    ∃ Φ : Fin (N-b) → Fin N → ℂ,
      (∀ i k, ∑ u, star (Φ i u) * Φ k u = if i = k then (1 : ℂ) else 0) ∧
      (∀ w ∈ W, ∀ k, ∑ u, star (Φ k u) * w u = 0) ∧
      (∀ y, y ∈ Submodule.span ℂ (Set.range Φ) ↔ ∀ w ∈ W, ∑ u, star (y u) * w u = 0) := by
  let e := antennaCoordinates N
  let U := W.map e.toLinearMap
  let V := Uᗮ.map e.symm.toLinearMap
  have hU : finrank ℂ U = b := (e.finrank_map_eq W).trans hW
  have hV : finrank ℂ V = N-b := by
    have hd := U.finrank_add_finrank_orthogonal
    rw [hU, finrank_euclideanSpace_fin] at hd
    exact (e.symm.finrank_map_eq Uᗮ).trans (by omega)
  have hv (y : Fin N → ℂ) : y ∈ V ↔ ∀ w ∈ W, ∑ u, star (y u) * w u = 0 := by
    have hmem : y ∈ V ↔ e y ∈ Uᗮ := by
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (e.apply_symm_apply x).symm ▸ hx
      · exact fun hy => ⟨e y, hy, e.symm_apply_apply y⟩
    rw [hmem, Submodule.mem_orthogonal']
    constructor
    · intro h w hw
      rw [← antenna_inner]
      exact h (e w) ⟨w, hw, rfl⟩
    · rintro h _ ⟨w, hw, rfl⟩
      exact (antenna_inner y w).trans (h w hw)
  obtain ⟨Φ, hΦ, hm, hs⟩ := exists_subspace_frame V hV
  exact ⟨Φ, hΦ, fun w hw k => (hv _).mp (hm k) w hw, hs.symm ▸ hv⟩

open Lean in
run_cmd do
  for decl in #[``antenna_inner, ``exists_subspace_frame, ``synthesize_mem, ``exists_receive_frame] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
