import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts
import Mathlib.Data.Matrix.Block

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Matrix Module
open scoped BigOperators

private def graphMap {a b c : ℕ} (e : (Fin a ⊕ Fin b) ≃ Fin c)
    (A : Matrix (Fin b) (Fin a) ℂ) : (Fin a → ℂ) →ₗ[ℂ] (Fin c → ℂ) where
  toFun v := Sum.elim v (A *ᵥ v) ∘ e.symm
  map_add' v w := by ext i; cases h : e.symm i <;> simp [h, Matrix.mulVec_add]
  map_smul' z v := by ext i; cases h : e.symm i <;> simp [h, Matrix.mulVec_smul]

private theorem graphMap_injective {a b c : ℕ} (e : (Fin a ⊕ Fin b) ≃ Fin c)
    (A : Matrix (Fin b) (Fin a) ℂ) : Function.Injective (graphMap e A) := by
  intro v w h
  funext i
  have := congrFun h (e (.inl i))
  simpa [graphMap] using this

 theorem graph_blocks_feasible {K M N : ℕ} (p : DimensionPair M N)
    (em : (Fin p.1.val ⊕ Fin (M-p.1.val)) ≃ Fin M)
    (en : (Fin p.2.val ⊕ Fin (N-p.2.val)) ≃ Fin N)
    (α : Fin K → Matrix (Fin (M-p.1.val)) (Fin p.1.val) ℂ)
    (β : Fin K → Matrix (Fin (N-p.2.val)) (Fin p.2.val) ℂ)
    (A : CrossArray K M N)
    (h : ∀ (i j : Fin K) (hij : i ≠ j),
      let H := Matrix.of (fun b a => A ⟨(j,i,en b,em a),hij.symm⟩)
      H.toBlocks₂₁ = β j * (H.toBlocks₁₁ + H.toBlocks₁₂ * α i) - H.toBlocks₂₂ * α i) :
    A ∈ tupleSet ((fun _ => p.1),(fun _ => p.2)) := by
  classical
  let f := fun i => graphMap em (α i)
  let g := fun j => graphMap en (β j)
  change ∃ C : Configuration (crossMaps A), (∀ i, finrank ℂ (C.V i) = p.1.val) ∧
    (∀ j, finrank ℂ (C.W j) = p.2.val)
  refine ⟨⟨fun i => (f i).range, fun j => (g j).range, ?_⟩, ?_, ?_⟩
  · intro i j hij v hv
    obtain ⟨z,⟨u,rfl⟩,rfl⟩ := hv
    let H : Matrix (Fin p.2.val ⊕ Fin (N-p.2.val)) (Fin p.1.val ⊕ Fin (M-p.1.val)) ℂ :=
      Matrix.of (fun b a => A ⟨(j,i,en b,em a),hij.symm⟩)
    let B : Matrix (Fin N) (Fin M) ℂ := Matrix.of (fun b a => A ⟨(j,i,b,a),hij.symm⟩)
    let w := H.toBlocks₁₁ *ᵥ u + H.toBlocks₁₂ *ᵥ (α i *ᵥ u)
    refine ⟨w, ?_⟩
    have Hprod : H *ᵥ Sum.elim u (α i *ᵥ u) = Sum.elim w (β j *ᵥ w) := by
      have hb := h i j hij
      change H.toBlocks₂₁ = β j * (H.toBlocks₁₁ + H.toBlocks₁₂ * α i) - H.toBlocks₂₂ * α i at hb
      rw [← Matrix.fromBlocks_toBlocks H, Matrix.fromBlocks_mulVec]
      congr 1
      dsimp [w]
      rw [hb]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
      rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add]
    have hp : H *ᵥ Sum.elim u (α i *ᵥ u) =
        (B *ᵥ (graphMap em (α i) u)) ∘ en := by
      simpa [H,B, graphMap, Matrix.submatrix] using
        (Matrix.submatrix_mulVec_equiv B (Sum.elim u (α i *ᵥ u)) en em)
    ext a
    have he := congrFun (Hprod.symm.trans hp) (en.symm a)
    simpa [f,g,graphMap, crossMaps, hij.symm, Matrix.toLin'_apply, B] using he
  · intro i
    rw [LinearMap.finrank_range_of_inj (graphMap_injective em (α i))]
    simp
  · intro j
    rw [LinearMap.finrank_range_of_inj (graphMap_injective en (β j))]
    simp

open Lean in
run_cmd do
  for decl in #[``graph_blocks_feasible] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
