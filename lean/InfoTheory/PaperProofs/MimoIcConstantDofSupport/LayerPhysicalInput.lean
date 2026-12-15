import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerPhysicalNoise
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- Clean input block expressed in the real coordinates of each layer. -/
def layerCleanCoordinates {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (x : Fin n → Fin M → ℂ) :
    ∀ i : Fin L, Fin n → Fin (u i.val * 2) → ℝ :=
  fun i t a => layerFrameCoordinate Φ (x t) i a

/-- The physical input block with independent complex Gaussian noise, projected
onto the real coordinates of every layer. -/
def layerPhysicalNoisyLaw {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ε : ℝ)
    (ν : Measure (Fin n → Fin M → ℂ)) :
    Measure (∀ i : Fin L, Fin n → Fin (u i.val * 2) → ℝ) :=
  (ν.prod (Measure.pi (fun _ : Fin n => tinNoiseLaw K M))).map
    (fun z i t a => layerFrameCoordinate Φ
      (z.1 t + Real.sqrt ε • (fun b => (z.2 t (j,b,false) : ℂ) +
        (z.2 t (j,b,true) : ℂ)*Complex.I)) i a)

/-- Physical Gaussian smoothing is exactly the independent unequal-layer
smoothing law used in the layer decomposition. -/
theorem layerPhysicalNoisyLaw_eq_smoothed {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (ε : ℝ) (hε : 0 ≤ ε) (ν : Measure (Fin n → Fin M → ℂ)) [IsProbabilityMeasure ν] :
    layerPhysicalNoisyLaw j Φ ε ν =
      smoothedLayerLaw (fun i => u i * 2) (ν.map (layerCleanCoordinates Φ)) ⟨ε/2, by positivity⟩ := by
  let C := layerCleanCoordinates (n := n) Φ
  let N : (Fin n → TinNoiseIndex K M → ℝ) → (∀ i : Fin L, Fin n → Fin (u i.val * 2) → ℝ) :=
    fun z i t a => layerNoiseExtraction j Φ ε (z t) i a
  have hC : Measurable C := by unfold C layerCleanCoordinates layerFrameCoordinate; fun_prop
  have hN : Measurable N := by unfold N layerNoiseExtraction layerFrameCoordinate; fun_prop
  have hprod := Measure.map_prod_map ν (Measure.pi (fun _ : Fin n => tinNoiseLaw K M)) hC hN
  rw [layerNoiseExtraction_block_law j Φ hΦ ε hε] at hprod
  unfold layerPhysicalNoisyLaw smoothedLayerLaw
  rw [hprod, Measure.map_map (by fun_prop) (hC.prodMap hN)]
  congr 1
  funext z
  ext i t a
  dsimp [C,N,layerCleanCoordinates,layerNoiseExtraction,layerFrameCoordinate]
  rw [map_add, map_smul]
  rfl

/-- Finite physical coordinate energy transfers to all clean layer coordinates. -/
theorem layerCleanCoordinates_sq_integrable {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ))
    (hν : ∀ t b, Integrable (fun x => ‖x t b‖^2) ν)
    (i : Fin L) (t : Fin n) (a : Fin (u i.val * 2)) :
    Integrable (fun x => (layerCleanCoordinates Φ x i t a)^2) ν := by
  have hm : MemLp (fun x : Fin n → Fin M → ℂ => x) 2 ν := by
    apply memLp_pi_iff.mpr
    intro t'
    apply memLp_pi_iff.mpr
    intro b
    exact (memLp_two_iff_integrable_sq_norm ((measurable_pi_apply b).comp (measurable_pi_apply t')).aestronglyMeasurable).mpr (hν t' b)
  have ht := (memLp_pi_iff.mp hm) t
  let F := realFrame (fun z => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm z))
  have hF := ht.continuousLinearMap_comp F.toContinuousLinearMap
  have ha := ((memLp_pi_iff.mp hF) (layerQuadratureEquiv u L (layerFlatIndexEquiv u L ⟨i,a⟩))).integrable_sq
  exact ha

open Lean in
run_cmd do
  for decl in #[``layerPhysicalNoisyLaw_eq_smoothed, ``layerCleanCoordinates_sq_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
