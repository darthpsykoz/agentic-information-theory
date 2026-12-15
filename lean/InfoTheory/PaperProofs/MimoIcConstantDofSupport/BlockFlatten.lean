import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianFlat
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

def blockUnflatten (n r : ℕ) : (Fin (n*r) → ℝ) ≃ᵐ (Fin n → Fin r → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin r => ℝ) finProdFinEquiv.symm).trans
    (MeasurableEquiv.curry (Fin n) (Fin r) ℝ)

@[simp] theorem blockUnflatten_apply {n r : ℕ} (x : Fin (n*r) → ℝ) (i : Fin n) (j : Fin r) :
    blockUnflatten n r x i j = x (finProdFinEquiv (i,j)) := by
  simp [blockUnflatten, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, MeasurableEquiv.curry]

theorem blockUnflatten_add {n r : ℕ} (x y : Fin (n*r) → ℝ) :
    blockUnflatten n r (x+y) = blockUnflatten n r x + blockUnflatten n r y := by
  ext i j
  simp

theorem blockUnflatten_gaussian {n r : ℕ} (v : ℝ≥0) :
    (vectorGaussian (0 : Fin (n*r) → ℝ) v).map (blockUnflatten n r) =
      Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v) := by
  rw [nested_vectorGaussian_eq_flat]
  congr 1
  funext x i j
  exact blockUnflatten_apply x i j

open Lean in
run_cmd do
  for decl in #[``blockUnflatten_apply, ``blockUnflatten_add, ``blockUnflatten_gaussian] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
