import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- A nonzero tensor vanishing on repeated indices has a full-dimensional
subspace spanned by its coordinate contractions. -/
theorem subspace_of_minor_tensor {m d : ℕ} (t : (Fin d → Fin m) → ℂ)
    (ht : t ≠ 0) (hz : ∀ u, ¬Function.Injective u → t u = 0) :
    ∃ V : Submodule ℂ (Fin m → ℂ), Module.finrank ℂ V = d ∧
      V ≤ Submodule.span ℂ (Set.range (fun p : (Fin d → Fin m) × Fin d =>
        fun i => t (Function.update p.1 p.2 i))) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, t u ≠ 0 := by
    by_contra h
    apply ht
    funext u
    simpa using not_exists.mp h u
  let v : Fin d → (Fin m → ℂ) := fun r i => t (Function.update u r i)
  have hdiag (r s : Fin d) : v r (u s) = if r = s then t u else 0 := by
    by_cases hrs : r = s
    · subst s
      simp [v]
    · have hn : ¬Function.Injective (Function.update u r (u s)) := by
        intro hinj
        apply hrs
        apply hinj
        have hsr : s ≠ r := fun h => hrs h.symm
        simp [hrs, hsr]
      simp [v, hrs, hz _ hn]
  have hv : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha r
    have h := congrFun ha (u r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right hu
  refine ⟨Submodule.span ℂ (Set.range v), ?_, ?_⟩
  · simpa using finrank_span_eq_card hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(u, r), rfl⟩

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``subspace_of_minor_tensor).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "subspace_of_minor_tensor depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
