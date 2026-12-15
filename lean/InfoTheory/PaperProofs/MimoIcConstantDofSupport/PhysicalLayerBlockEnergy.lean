import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerEnergy

/-! Averaged energy of a physical input layer. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 800000

def physicalLayerEnergyFactor {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (t : Fin L) : ℝ :=
  2 * ∑ k : Fin (u t.val), ∑ b : Fin M, ‖Φ ⟨t,k⟩ b‖^2

theorem physicalLayerEnergyFactor_nonneg {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (t : Fin L) : 0 ≤ physicalLayerEnergyFactor Φ t := by
  unfold physicalLayerEnergyFactor
  positivity

/-- For an arbitrary physical input law, layer analysis preserves an energy
bound up to a fixed frame-dependent coefficient. -/
theorem layerCleanCoordinates_energy_le {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ))
    [IsProbabilityMeasure ν]
    (hν : ∀ t b, Integrable (fun x => ‖x t b‖^2) ν)
    (power : ℝ) (henergy : (∫ x, ∑ t : Fin n, ∑ b : Fin M, ‖x t b‖^2 ∂ν) ≤ (n : ℝ)*power)
    (i : Fin L) :
    (∫ x, ∑ t : Fin n, ∑ a : Fin (u i.val*2), (x i t a)^2 ∂ν.map (layerCleanCoordinates Φ)) ≤
      (n : ℝ)*(physicalLayerEnergyFactor Φ i)*power := by
  have hc : Measurable (layerCleanCoordinates (n := n) Φ) := by unfold layerCleanCoordinates layerFrameCoordinate; fun_prop
  have he : Measurable (fun x : ∀ i : Fin L, Fin n → Fin (u i.val*2) → ℝ =>
      ∑ t : Fin n, ∑ a : Fin (u i.val*2), (x i t a)^2) := by fun_prop
  rw [integral_map hc.aemeasurable he.aestronglyMeasurable]
  have hi : Integrable (fun x : Fin n → Fin M → ℂ =>
      ∑ t : Fin n, ∑ a : Fin (u i.val*2), (layerCleanCoordinates Φ x i t a)^2) ν :=
    integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun a _ =>
      layerCleanCoordinates_sq_integrable Φ ν hν i t a))
  have hj : Integrable (fun x : Fin n → Fin M → ℂ =>
      physicalLayerEnergyFactor Φ i * (∑ t : Fin n, ∑ b : Fin M, ‖x t b‖^2)) ν :=
    (integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun b _ => hν t b))).const_mul _
  have hpoint (x : Fin n → Fin M → ℂ) :
      (∑ t : Fin n, ∑ a : Fin (u i.val*2), (layerCleanCoordinates Φ x i t a)^2) ≤
      physicalLayerEnergyFactor Φ i * (∑ t : Fin n, ∑ b : Fin M, ‖x t b‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    exact physical_layer_energy_le Φ (x t) i
  have hh := integral_mono hi hj hpoint
  rw [integral_const_mul] at hh
  have hcoef := physicalLayerEnergyFactor_nonneg Φ i
  have hb := mul_le_mul_of_nonneg_left henergy hcoef
  nlinarith

open Lean in
run_cmd do
  for decl in #[``physicalLayerEnergyFactor_nonneg, ``layerCleanCoordinates_energy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
