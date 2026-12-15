import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedBlockKL

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal

def timewiseLinear {k n r s : ℕ} (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    (Fin k → Fin n → Fin r → ℝ) →ₗ[ℝ] (Fin n → Fin s → ℝ) where
  toFun x t := L (fun i => x i t)
  map_add' x y := by ext t j; exact congrFun (map_add L (fun i => x i t) (fun i => y i t)) j
  map_smul' a x := by ext t j; exact congrFun (map_smul L a (fun i => x i t)) j

theorem timewiseLinear_surjective {k n r s : ℕ} (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (hL : Function.Surjective L) : Function.Surjective (timewiseLinear (n := n) L) := by
  intro y
  have h (t : Fin n) : ∃ x, L x = y t := hL (y t)
  choose x hx using h
  refine ⟨fun i t => x t i, ?_⟩
  ext t j
  exact congrFun (hx t) j

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``timewiseLinear_surjective).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "timewiseLinear_surjective depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
