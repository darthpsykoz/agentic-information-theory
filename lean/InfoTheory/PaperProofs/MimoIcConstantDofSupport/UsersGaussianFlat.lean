import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersAdditiveJoint
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveGaussianDensity
import Mathlib.Probability.ProductMeasure

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- A nested finite iid Gaussian product is the flat product under the standard
index equivalence. -/
theorem nested_vectorGaussian_eq_flat {k r : ℕ} (v : ℝ≥0) :
    Measure.pi (fun _ : Fin k => vectorGaussian (0 : Fin r → ℝ) v) =
      (vectorGaussian (0 : Fin (k*r) → ℝ) v).map
        (fun x i j => x (finProdFinEquiv (i,j))) := by
  let e : Fin k × Fin r ≃ Fin (k*r) := finProdFinEquiv
  have hflat : (Measure.pi (fun _ : Fin (k*r) => gaussianReal 0 v)).map
      (fun (x : Fin (k*r) → ℝ) (p : Fin k × Fin r) => x (e p)) =
        Measure.pi (fun _ : Fin k × Fin r => gaussianReal 0 v) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : Fin k × Fin r => gaussianReal 0 v)
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcurry : (Measure.pi (fun _ : Fin k × Fin r => gaussianReal 0 v)).map
      (fun x i j => x (i,j)) = Measure.pi (fun _ : Fin k => Measure.pi (fun _ : Fin r => gaussianReal 0 v)) := by
    have h := Measure.infinitePi_map_curry (fun (_ : Fin k) (_ : Fin r) => gaussianReal 0 v)
    simp only [Measure.infinitePi_eq_pi] at h
    change (Measure.pi (fun _ : Fin k × Fin r => gaussianReal 0 v)).map
      (fun x i j => x (i,j)) = _ at h
    exact h
  unfold vectorGaussian
  simp only [Pi.zero_apply]
  rw [← hcurry, ← hflat, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``nested_vectorGaussian_eq_flat).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "nested_vectorGaussian_eq_flat depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
