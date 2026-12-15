import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameGaussianScale
import Mathlib.Probability.ProductMeasure

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

def layerFlatIndexEquiv (u : ℕ → ℕ) (L : ℕ) :
    (Σ i : Fin L, Fin (u i.val * 2)) ≃ (layerFrameIndex u L × Fin 2) where
  toFun p := (⟨p.1,(finProdFinEquiv.symm p.2).1⟩,(finProdFinEquiv.symm p.2).2)
  invFun q := ⟨q.1.1, finProdFinEquiv (q.1.2,q.2)⟩
  left_inv p := by
    rcases p with ⟨i,a⟩
    change (⟨i, (finProdFinEquiv (m := u i.val) (n := 2)) ((finProdFinEquiv (m := u i.val) (n := 2)).symm a)⟩ : Σ i : Fin L, Fin (u i.val * 2)) = ⟨i,a⟩
    rw [Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨⟨i,a⟩,b⟩
    simp

/-- Reindexing an iid Gaussian family by unequal layer widths yields the
independent vector Gaussian law in each layer. -/
theorem layerGaussian_reindex {u : ℕ → ℕ} {L : ℕ} (v : ℝ≥0) :
    (Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 v)).map
      (fun x (i : Fin L) (a : Fin (u i.val * 2)) => x (layerFlatIndexEquiv u L ⟨i,a⟩)) =
      Measure.pi (fun i : Fin L => vectorGaussian (0 : Fin (u i.val * 2) → ℝ) v) := by
  let e := layerFlatIndexEquiv u L
  let I := Σ i : Fin L, Fin (u i.val * 2)
  have hpi : (Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 v)).map
      (fun (x : layerFrameIndex u L × Fin 2 → ℝ) (p : I) => x (e p)) = Measure.pi (fun _ : I => gaussianReal 0 v) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : I => gaussianReal 0 v)
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcurry : (Measure.pi (fun _ : I => gaussianReal 0 v)).map
      (fun x i a => x ⟨i,a⟩) = Measure.pi (fun i : Fin L =>
        Measure.pi (fun _ : Fin (u i.val * 2) => gaussianReal 0 v)) := by
    have h := Measure.infinitePi_map_piCurry (fun (i : Fin L) (_ : Fin (u i.val * 2)) => gaussianReal 0 v)
    simp only [Measure.infinitePi_eq_pi] at h
    change (Measure.pi (fun _ : I => gaussianReal 0 v)).map (fun x i a => x ⟨i,a⟩) = _ at h
    exact h
  simp only [vectorGaussian, Pi.zero_apply]
  rw [← hcurry, ← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``layerGaussian_reindex).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "layerGaussian_reindex depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
