import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodeInputEnergy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 800000

theorem layerFrameCoordinate_eq_realFrame {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (x : Fin M → ℂ) (t : Fin L) :
    layerFrameCoordinate Φ x t = realFrame (fun a => Φ ⟨t,a⟩) x := by
  funext a
  obtain ⟨⟨k,q⟩,rfl⟩ := (finProdFinEquiv (m := u t.val) (n := 2)).surjective a
  have hi : layerFlatIndexEquiv u L ⟨t, finProdFinEquiv (k,q)⟩ = ((⟨t,k⟩ : layerFrameIndex u L),q) := by
    change ((⟨t,(finProdFinEquiv.symm (finProdFinEquiv (k,q))).1⟩ : layerFrameIndex u L),
      (finProdFinEquiv.symm (finProdFinEquiv (k,q))).2) = _
    rw [Equiv.symm_apply_apply]
  unfold layerFrameCoordinate
  rw [hi]
  change projectionRealVector (fun k => ∑ b, star (Φ ((Fintype.equivFin (layerFrameIndex u L)).symm k) b) * x b)
    (finProdFinEquiv (Fintype.equivFin (layerFrameIndex u L) ⟨t,k⟩,q)) =
      projectionRealVector (fun k => ∑ b, star (Φ ⟨t,k⟩ b) * x b) (finProdFinEquiv (k,q))
  simp only [projectionRealVector, Equiv.symm_apply_apply]

theorem physical_layer_energy_le {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (x : Fin M → ℂ) (t : Fin L) :
    (∑ a : Fin (u t.val * 2), (layerFrameCoordinate Φ x t a)^2) ≤
      (2 * ∑ k : Fin (u t.val), ∑ b : Fin M, ‖Φ ⟨t,k⟩ b‖^2) *
        (∑ b : Fin M, ‖x b‖^2) := by
  rw [layerFrameCoordinate_eq_realFrame]
  exact realFrame_energy_le (fun a => Φ ⟨t,a⟩) x

open Lean in
run_cmd do
  for decl in #[``layerFrameCoordinate_eq_realFrame, ``physical_layer_energy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
