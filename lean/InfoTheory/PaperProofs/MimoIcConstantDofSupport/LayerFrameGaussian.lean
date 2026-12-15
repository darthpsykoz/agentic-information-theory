import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrame
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianFlat

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

abbrev layerFrameIndex (u : ℕ → ℕ) (L : ℕ) := Σ i : Fin L, Fin (u i.val)

def layerQuadratureEquiv (u : ℕ → ℕ) (L : ℕ) :
    (layerFrameIndex u L × Fin 2) ≃ Fin (Fintype.card (layerFrameIndex u L) * 2) :=
  (Equiv.prodCongr (Fintype.equivFin (layerFrameIndex u L)) (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Independent real quadratures of all orthonormal complex frame coordinates,
indexed by layer, within-layer coordinate, and real/imaginary part. -/
theorem layerFrameGaussian_standard {u : ℕ → ℕ} {L K M : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0) :
    (tinNoiseLaw K M).map (fun (z : TinNoiseIndex K M → ℝ) (q : layerFrameIndex u L × Fin 2) =>
      Real.sqrt 2 * realFrame (fun a => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm a))
        (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)
        (layerQuadratureEquiv u L q)) =
      Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 1) := by
  let E := Fintype.equivFin (layerFrameIndex u L)
  let F : Fin (Fintype.card (layerFrameIndex u L)) → Fin M → ℂ := fun a => Φ (E.symm a)
  have hF : ∀ a b, ∑ x, star (F a x) * F b x = if a = b then (1 : ℂ) else 0 := by
    intro a b
    simpa [F, E.symm.injective.eq_iff] using hΦ (E.symm a) (E.symm b)
  have hstd := tinNoiseLaw_map_orthonormal_rows j (realFrame F) (realFrame_orthonormal F hF)
  let q := layerQuadratureEquiv u L
  have hq := Measure.pi_map_piCongrLeft q.symm (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 1)
  have hr : (Measure.pi (fun _ : Fin (Fintype.card (layerFrameIndex u L)*2) => gaussianReal 0 1)).map
      (fun x p => x (q p)) = Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 1) := by
    convert hq using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm : Measurable (fun z : TinNoiseIndex K M → ℝ => Real.sqrt 2 • realFrame F
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) := by fun_prop
  have hreindex : Measurable (fun x : Fin (Fintype.card (layerFrameIndex u L)*2) → ℝ => fun p => x (q p)) := by fun_prop
  rw [← hr, ← hstd, Measure.map_map hreindex hm]
  congr 1

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``layerFrameGaussian_standard).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "layerFrameGaussian_standard depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
