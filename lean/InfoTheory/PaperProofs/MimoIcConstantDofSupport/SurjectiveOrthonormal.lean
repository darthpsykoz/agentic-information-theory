import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveRows

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module InnerProductSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

/-- Gram–Schmidt expresses independent matrix rows in an orthonormal row family. -/
theorem independent_rows_orthonormal_decomposition {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (hM : LinearIndependent ℝ M.row) :
    ∃ (a : Fin m → Fin n → ℝ) (c : Fin m → Fin m → ℝ),
      (∀ i j, ∑ u, a i u * a j u = if i = j then 1 else 0) ∧
      (∀ i u, M i u = ∑ k, c i k * a k u) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let r : Fin m → EuclideanSpace ℝ (Fin n) := fun i => e (M.row i)
  have hr : LinearIndependent ℝ r := hM.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let b := gramSchmidtNormed ℝ r
  have hb : Orthonormal ℝ b := gramSchmidtNormed_orthonormal hr
  have hspan : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range r) := by
    exact (span_gramSchmidtNormed_range r).trans (span_gramSchmidt ℝ r)
  have hrep (i : Fin m) : ∃ c : Fin m → ℝ, ∑ k, c k • b k = r i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose c hc using hrep
  refine ⟨fun i u => b i u, c, ?_, ?_⟩
  · intro i j
    have h := (orthonormal_iff_ite.mp hb) i j
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
  · intro i u
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z u) (hc i)
    simpa [r,e, Finset.sum_apply, smul_eq_mul] using h.symm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``independent_rows_orthonormal_decomposition).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "independent_rows_orthonormal_decomposition depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
