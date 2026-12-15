import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Matrix
open scoped BigOperators

 theorem exists_minor_tensor {m d : ℕ} (V : Submodule ℂ (Fin m → ℂ))
    (hv : Module.finrank ℂ V = d) :
    ∃ t : (Fin d → Fin m) → ℂ, t ≠ 0 ∧
      (∀ u, ¬Function.Injective u → t u = 0) ∧
      ∀ u (r : Fin d), (fun i => t (Function.update u r i)) ∈ V := by
  classical
  obtain ⟨s,A,hb,_⟩ := graph_chart V hv
  let e : Fin d ≃ ↥s.val := (Finset.equivFinOfCardEq s.property).symm
  let b : Fin d → Fin m → ℂ := fun j => graphVector s.val A (e j)
  have hbV (j : Fin d) : b j ∈ V := hb (e j)
  have hdelta (i j : Fin d) : b j (e i).val = if i = j then 1 else 0 := by
    have hz : (∑ r : ↥(s.valᶜ), (Pi.single r.val (A (e j) r) : Fin m → ℂ) (e i).val) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hne : (e i).val ≠ r.val := fun h => (Finset.mem_compl.mp r.property) (h ▸ (e i).property)
      simp [hne]
    simp only [b, graphVector, Pi.add_apply, Finset.sum_apply]
    rw [hz, add_zero]
    simp [Pi.single_apply, Subtype.ext_iff, e.injective.eq_iff, eq_comm]
  let B (u : Fin d → Fin m) : Matrix (Fin d) (Fin d) ℂ := fun r j => b j (u r)
  let t : (Fin d → Fin m) → ℂ := fun u => (B u).det
  refine ⟨t, ?_, ?_, ?_⟩
  · intro ht
    have hmat : B (fun i => (e i).val) = 1 := by
      ext i j
      simp [B, hdelta, Matrix.one_apply]
    have hnon : t (fun i => (e i).val) = 1 := by simp [t,hmat]
    rw [ht] at hnon
    simp at hnon
  · intro u hu
    obtain ⟨i,j,heq,hij⟩ : ∃ i j, u i = u j ∧ i ≠ j := by simpa [Function.Injective] using hu
    exact Matrix.det_zero_of_row_eq hij (by funext k; simp [B,heq])
  · intro u r
    let M := B u
    let coeff : Fin d → ℂ := fun j => M.transpose.adjugate r j
    have ht (i : Fin m) : t (Function.update u r i) = ∑ j, coeff j * b j i := by
      have heq : B (Function.update u r i) = M.updateRow r (fun j => b j i) := by
        ext a c
        by_cases har : a = r <;> simp [B, M, Matrix.updateRow, Function.update_apply, har]
      change (B (Function.update u r i)).det = _
      rw [heq, ← Matrix.cramer_transpose_apply]
      rw [Matrix.cramer_eq_adjugate_mulVec]
      rfl
    have hsum : (∑ j, coeff j • b j) ∈ V := V.sum_mem (fun j _ => V.smul_mem _ (hbV j))
    convert hsum using 1
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ht i

open Lean in
run_cmd do
  for decl in #[``exists_minor_tensor] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
