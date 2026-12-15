import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerGaussianReindex
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- Time and layer are interchangeable for independent Gaussian blocks, even
when the layer widths differ. -/
theorem layerTimeGaussian_swap {n L : ℕ} (r : ℕ → ℕ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun i : Fin L => vectorGaussian (0 : Fin (r i.val) → ℝ) v))).map
      (fun z (i : Fin L) (t : Fin n) => z t i) = layerNoise (n := n) r v := by
  let X : Fin L → Type := fun i => Fin (r i.val) → ℝ
  let G : ∀ i, Measure (X i) := fun i => vectorGaussian (0 : Fin (r i.val) → ℝ) v
  let I := Σ i : Fin L, Fin n
  let J := Σ _ : Fin n, Fin L
  let e : I ≃ J := {
    toFun := fun p => ⟨p.2,p.1⟩
    invFun := fun p => ⟨p.2,p.1⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by intro p; cases p; rfl }
  have h1 : (Measure.pi (fun _ : Fin n => Measure.pi G)).map
      (fun z (p : J) => z p.1 p.2) = Measure.pi (fun p : J => G p.2) := by
    have h := Measure.infinitePi_map_piCurry_symm (fun (_ : Fin n) (i : Fin L) => G i)
    simp only [Measure.infinitePi_eq_pi] at h
    change (Measure.pi (fun _ : Fin n => Measure.pi G)).map (fun z (p : J) => z p.1 p.2) = _ at h
    exact h
  have h2 : (Measure.pi (fun p : J => G p.2)).map (fun z (p : I) => z (e p)) =
      Measure.pi (fun p : I => G p.1) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun p : I => G p.1)
    convert h using 1
    congr 1
  have h3 : (Measure.pi (fun p : I => G p.1)).map (fun z i t => z ⟨i,t⟩) =
      Measure.pi (fun i : Fin L => Measure.pi (fun _ : Fin n => G i)) := by
    have h := Measure.infinitePi_map_piCurry (fun (i : Fin L) (_ : Fin n) => G i)
    simp only [Measure.infinitePi_eq_pi] at h
    change (Measure.pi (fun p : I => G p.1)).map (fun z i t => z ⟨i,t⟩) = _ at h
    exact h
  change _ = Measure.pi (fun i : Fin L => Measure.pi (fun _ : Fin n => G i))
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``layerTimeGaussian_swap).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "layerTimeGaussian_swap depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
