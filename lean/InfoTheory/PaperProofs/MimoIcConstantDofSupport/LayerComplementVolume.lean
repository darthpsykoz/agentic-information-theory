import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerVolumeReindex
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators

def layerComplementSplit (u : ℕ → ℕ) (L c : ℕ)
    (x : ((layerFrameIndex u L × Fin 2) ⊕ (Fin c × Fin 2)) → ℝ) :
    (∀ i : Fin L, Fin (u i.val*2) → ℝ) × (Fin (c*2) → ℝ) :=
  (layerVolumeReindex u L (fun z => x (Sum.inl z)),
    fun a => x (Sum.inr (finProdFinEquiv.symm a)))

/-- Split layer and complement quadratures and retain the unequal-width
layer layout, preserving product Lebesgue measure. -/
theorem layerComplementSplit_map (u : ℕ → ℕ) (L c : ℕ) :
    (volume : Measure (((layerFrameIndex u L × Fin 2) ⊕ (Fin c × Fin 2)) → ℝ)).map
      (layerComplementSplit u L c) =
    (Measure.pi (fun i : Fin L => (volume : Measure (Fin (u i.val*2) → ℝ)))).prod
      (volume : Measure (Fin (c*2) → ℝ)) := by
  let A := layerFrameIndex u L × Fin 2
  let B := Fin c × Fin 2
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => ℝ)
  let f := layerVolumeReindex u L
  let g : (B → ℝ) → (Fin (c*2) → ℝ) := fun x a => x (finProdFinEquiv.symm a)
  have hf : Measurable f := by unfold f layerVolumeReindex; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hs : (volume : Measure ((A ⊕ B) → ℝ)).map e =
      (volume : Measure (A → ℝ)).prod (volume : Measure (B → ℝ)) := by
    exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => ℝ)).map_eq
  have hgmap : (volume : Measure (B → ℝ)).map g = (volume : Measure (Fin (c*2) → ℝ)) := by
    rw [volume_pi, volume_pi]
    have h := Measure.pi_map_piCongrLeft (finProdFinEquiv (m := c) (n := 2))
      (fun _ : Fin (c*2) => (volume : Measure ℝ))
    convert h using 1
    congr 1
    funext x a
    simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm := Measure.map_prod_map (volume : Measure (A → ℝ)) (volume : Measure (B → ℝ)) hf hg
  rw [layerVolumeReindex_map, hgmap] at hm
  rw [hm, ← hs, Measure.map_map (hf.prodMap hg) e.measurable]
  rfl

open Lean in
run_cmd do
  for decl in #[``layerComplementSplit_map] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
