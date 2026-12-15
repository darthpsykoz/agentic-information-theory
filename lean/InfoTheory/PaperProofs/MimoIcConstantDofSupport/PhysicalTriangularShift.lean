import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangular

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- If lower input layers vanish, physical cross outputs have exactly the
triangular diagonal-plus-higher-layer form. -/
theorem physicalCross_eq_triangular {K M N L m : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K)
    (hz : ∀ t p : Fin L, t.val < p.val → physicalCrossLayerMap u w H Ψ Φ j t p = 0)
    (x : Fin K → LayerBlocks (fun a => u a*2) m L) :
    (fun t q => realFrame (Φ j t) (∑ i : {i : Fin K // i ≠ j}, H j i
      (∑ p : Fin L, synthesize (Ψ i p) (x i p q)))) =
      triangularOutput (fun a => u a*2) (fun a => w a*2)
        (fun t => physicalCrossLayerMap u w H Ψ Φ j t t)
        (fun t => physicalHigherLayerShift u w H Ψ Φ j t) x := by
  funext t q
  rw [physicalCross_expansion]
  have hzero (p : Fin L) (hp : t.val < p.val) :
      physicalCrossLayerMap u w H Ψ Φ j t p (fun i => x i p q) = 0 := by
    rw [hz t p hp]
    rfl
  rw [fin_sum_prefix_of_later_zero t _ hzero]
  rfl

/-- The earlier-layer shift is measurable. -/
theorem physicalHigherLayerShift_measurable {K M N L m : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t : Fin L) : Measurable (physicalHigherLayerShift (m := m) u w H Ψ Φ j t) := by
  unfold physicalHigherLayerShift
  apply measurable_pi_lambda
  intro q
  apply Finset.measurable_sum
  intro p hp
  have hm := (physicalCrossLayerMap u w H Ψ Φ j t ⟨p.val,lt_trans p.isLt t.isLt⟩).continuous_of_finiteDimensional.measurable
  exact hm.comp (by fun_prop)

/-- Finite coordinate moments of the prefix imply finite coordinate moments
of the higher-layer shift. -/
theorem physicalHigherLayerShift_sq_integrable {K M N L m : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t : Fin L)
    (μ : Fin K → Measure (layerPrefix (m := m) (fun a => u a*2) t)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i p q a, Integrable (fun x => (x p q a)^2) (μ i))
    (q : Fin m) (b : Fin (w t.val*2)) :
    Integrable (fun x => (physicalHigherLayerShift u w H Ψ Φ j t x q b)^2) (Measure.pi μ) := by
  have hcoord (p : Fin t.val) : MemLp (fun x : Fin K → layerPrefix (m := m) (fun a => u a*2) t =>
      fun i => x i p q) 2 (Measure.pi μ) := by
    apply memLp_pi_iff.mpr
    intro i
    apply memLp_pi_iff.mpr
    intro a
    have hp0 : Measurable (fun x : layerPrefix (m := m) (fun a => u a*2) t => x p) := measurable_pi_apply p
    have hq0 : Measurable (fun x : layerPrefix (m := m) (fun a => u a*2) t => x p q) := (measurable_pi_apply q).comp hp0
    have ha0 : Measurable (fun x : layerPrefix (m := m) (fun a => u a*2) t => x p q a) := (measurable_pi_apply a).comp hq0
    have hi : MemLp (fun x : layerPrefix (m := m) (fun a => u a*2) t => x p q a) 2 (μ i) :=
      (memLp_two_iff_integrable_sq ha0.aestronglyMeasurable).mpr (hμ i p q a)
    exact hi.comp_measurePreserving (measurePreserving_eval μ i)
  have hout : MemLp (fun x : Fin K → layerPrefix (m := m) (fun a => u a*2) t =>
      ∑ p : Fin t.val, physicalCrossLayerMap u w H Ψ Φ j t
        ⟨p.val,lt_trans p.isLt t.isLt⟩ (fun i => x i p q) b) 2 (Measure.pi μ) := by
    apply memLp_finsetSum
    intro p hp
    have hm := (hcoord p).continuousLinearMap_comp
      (physicalCrossLayerMap u w H Ψ Φ j t ⟨p.val,lt_trans p.isLt t.isLt⟩).toContinuousLinearMap
    exact (memLp_pi_iff.mp hm) b
  simpa [physicalHigherLayerShift, Finset.sum_apply] using hout.integrable_sq

open Lean in
run_cmd do
  for decl in #[``physicalCross_eq_triangular, ``physicalHigherLayerShift_measurable,
      ``physicalHigherLayerShift_sq_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
