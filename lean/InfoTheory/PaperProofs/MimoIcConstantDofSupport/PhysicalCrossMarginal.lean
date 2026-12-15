import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCrossLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- The actual projected physical output marginal is the canonical triangular
output law on independently Gaussian-smoothed layers. -/
theorem physicalCrossOutputLaw_snd_eq_triangular {K M N L n : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (horth : ∀ (i : Fin K) (a b : layerFrameIndex u L), ∑ c, star (Ψ i a.1 a.2 c) * Ψ i b.1 b.2 c = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (fun a : layerFrameIndex u L => Ψ i a.1 a.2)) = ⊤)
    (j : Fin K) (hz : ∀ t p : Fin L, t.val < p.val → physicalCrossLayerMap u w H Ψ Φ j t p = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)] :
    (physicalCrossOutputLaw u w H Φ j ε ν).snd =
      triangularOutputLaw (fun a => u a*2) (fun a => w a*2)
        (fun i => smoothedLayerLaw (fun a => u a*2)
          ((ν i).map (layerCleanCoordinates (fun a => Ψ i a.1 a.2))) ⟨ε/2, by positivity⟩)
        (fun t => physicalCrossLayerMap u w H Ψ Φ j t t)
        (fun t => physicalHigherLayerShift u w H Ψ Φ j t) := by
  rw [physicalCrossOutputLaw_eq_triangular u w H Ψ Φ horth hspan j hz ε hε ν]
  unfold triangularReceiverJoint triangularOutputLaw Measure.snd
  have ht : Measurable (triangularOutput (fun a => u a*2) (fun a => w a*2)
      (fun t => physicalCrossLayerMap u w H Ψ Φ j t t)
      (fun t => physicalHigherLayerShift (m := n) u w H Ψ Φ j t)) := by
    unfold triangularOutput layerRestriction
    have hs (t : Fin L) := physicalHigherLayerShift_measurable (m := n) u w H Ψ Φ j t
    fun_prop
  rw [Measure.map_map measurable_snd (measurable_const.prodMk ht)]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``physicalCrossOutputLaw_snd_eq_triangular).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "physicalCrossOutputLaw_snd_eq_triangular depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
