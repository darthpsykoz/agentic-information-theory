import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianFactorDensity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- A surjective matrix has linearly independent row vectors. -/
theorem surjective_matrix_linearIndependent_rows {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : Function.Surjective M.mulVec) : LinearIndependent ℝ M.row := by
  have hr : M.rank = Fintype.card (Fin m) := Matrix.mulVec_surjective_iff_rank_eq_card.mp hM
  rw [M.rank_eq_finrank_span_row] at hr
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  simpa [Set.finrank] using hr.symm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``surjective_matrix_linearIndependent_rows).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "surjective_matrix_linearIndependent_rows depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
