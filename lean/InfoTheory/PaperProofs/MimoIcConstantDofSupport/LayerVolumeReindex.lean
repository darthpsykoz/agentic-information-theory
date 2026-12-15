import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerGaussianReindex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators

/-- Reindex the real and imaginary coordinates of an unequal collection of
complex layer vectors into the physical layer layout. -/
def layerVolumeReindex (u : ℕ → ℕ) (L : ℕ) :
    (layerFrameIndex u L × Fin 2 → ℝ) → (∀ i : Fin L, Fin (u i.val * 2) → ℝ) :=
  fun x i a => x (layerFlatIndexEquiv u L ⟨i,a⟩)

/-- The unequal-width quadrature reindexing preserves product Lebesgue
measure, also when a layer or the complete collection is empty. -/
theorem layerVolumeReindex_map (u : ℕ → ℕ) (L : ℕ) :
    (volume : Measure (layerFrameIndex u L × Fin 2 → ℝ)).map (layerVolumeReindex u L) =
      Measure.pi (fun i : Fin L => (volume : Measure (Fin (u i.val * 2) → ℝ))) := by
  let e := layerFlatIndexEquiv u L
  let I := Σ i : Fin L, Fin (u i.val * 2)
  have hpi : (Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => (volume : Measure ℝ))).map
      (fun (x : layerFrameIndex u L × Fin 2 → ℝ) (p : I) => x (e p)) =
      Measure.pi (fun _ : I => (volume : Measure ℝ)) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : I => (volume : Measure ℝ))
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  let c := MeasurableEquiv.piCurry (fun (i : Fin L) (_ : Fin (u i.val * 2)) => ℝ)
  have hinv : (Measure.pi (fun i : Fin L => Measure.pi (fun _ : Fin (u i.val * 2) => (volume : Measure ℝ)))).map c.symm =
      Measure.pi (fun _ : I => (volume : Measure ℝ)) := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply c.symm.measurable (MeasurableSet.univ_pi hA)]
    have hp : c.symm ⁻¹' Set.univ.pi A = Set.univ.pi (fun i : Fin L => Set.univ.pi (fun j : Fin (u i.val * 2) => A ⟨i,j⟩)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h i j
        exact h ⟨i,j⟩
      · intro h ij
        exact h ij.1 ij.2
    rw [hp, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_sigma]
  have hcurry : (Measure.pi (fun _ : I => (volume : Measure ℝ))).map
      (fun x i a => x ⟨i,a⟩) = Measure.pi (fun i : Fin L =>
        Measure.pi (fun _ : Fin (u i.val * 2) => (volume : Measure ℝ))) := by
    have hh := congrArg (fun μ => μ.map c) hinv
    rw [Measure.map_map c.measurable c.symm.measurable, c.self_comp_symm, Measure.map_id] at hh
    exact hh.symm
  rw [volume_pi]
  simp_rw [volume_pi]
  rw [← hcurry, ← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  for decl in #[``layerVolumeReindex_map] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
