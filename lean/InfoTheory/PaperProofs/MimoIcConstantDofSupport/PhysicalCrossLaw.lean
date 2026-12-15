import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameReconstruction

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- Actual complex input plus independently generated noise at every time. -/
def physicalNoisyInputLaw {K M n : ℕ} (i : Fin K) (ε : ℝ)
    (ν : Measure (Fin n → Fin M → ℂ)) : Measure (Fin n → Fin M → ℂ) :=
  (ν.prod (Measure.pi (fun _ : Fin n => tinNoiseLaw K M))).map
    (fun z t => z.1 t + Real.sqrt ε • (fun b => (z.2 t (i,b,false) : ℂ) +
      (z.2 t (i,b,true) : ℂ)*Complex.I))

instance physicalNoisyInputLaw_probability {K M n : ℕ} (i : Fin K) (ε : ℝ)
    (ν : Measure (Fin n → Fin M → ℂ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (physicalNoisyInputLaw i ε ν) := by
  unfold physicalNoisyInputLaw
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

/-- Grouped frame coordinates of actual noisy complex inputs are exactly the
physical layer law. -/
theorem physicalNoisyInputLaw_map_coordinates {u : ℕ → ℕ} {L K M n : ℕ} (i : Fin K)
    (Ψ : layerFrameIndex u L → Fin M → ℂ) (ε : ℝ) (ν : Measure (Fin n → Fin M → ℂ)) :
    (physicalNoisyInputLaw i ε ν).map (layerCleanCoordinates Ψ) = layerPhysicalNoisyLaw i Ψ ε ν := by
  unfold physicalNoisyInputLaw layerPhysicalNoisyLaw
  rw [Measure.map_map (by unfold layerCleanCoordinates layerFrameCoordinate; fun_prop) (by fun_prop)]
  rfl

/-- Actual projected cross-link output block, before grouping into layers. -/
def physicalCrossOutputLaw {K M N L n : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (ε : ℝ) (ν : Fin K → Measure (Fin n → Fin M → ℂ)) :
    Measure (Unit × LayerBlocks (fun a => w a*2) n L) :=
  (Measure.pi (fun i => physicalNoisyInputLaw i ε (ν i))).map
    (fun x => ((), fun t q => realFrame (Φ j t)
      (∑ i : {i : Fin K // i ≠ j}, H j i (x i q))))

/-- Full orthonormal input frames identify the actual projected cross-link
law with the triangular law built from the independent smoothed layer laws. -/
theorem physicalCrossOutputLaw_eq_triangular {K M N L n : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (horth : ∀ (i : Fin K) (a b : layerFrameIndex u L), ∑ c, star (Ψ i a.1 a.2 c) * Ψ i b.1 b.2 c = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (fun a : layerFrameIndex u L => Ψ i a.1 a.2)) = ⊤)
    (j : Fin K)
    (hz : ∀ t p : Fin L, t.val < p.val → physicalCrossLayerMap u w H Ψ Φ j t p = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)] :
    physicalCrossOutputLaw u w H Φ j ε ν =
      triangularReceiverJoint (fun a => u a*2) (fun a => w a*2)
        (fun i => smoothedLayerLaw (fun a => u a*2)
          ((ν i).map (layerCleanCoordinates (fun a => Ψ i a.1 a.2))) ⟨ε/2, by positivity⟩)
        (fun t => physicalCrossLayerMap u w H Ψ Φ j t t)
        (fun t => physicalHigherLayerShift u w H Ψ Φ j t) := by
  let U : Fin K → Measure (Fin n → Fin M → ℂ) := fun i => physicalNoisyInputLaw i ε (ν i)
  let C : ∀ i : Fin K, (Fin n → Fin M → ℂ) → LayerBlocks (fun a => u a*2) n L :=
    fun i => layerCleanCoordinates (fun a => Ψ i a.1 a.2)
  have hC (i : Fin K) : Measurable (C i) := by unfold C layerCleanCoordinates layerFrameCoordinate; fun_prop
  have hmeasure (i : Fin K) : (U i).map (C i) = smoothedLayerLaw (fun a => u a*2)
      ((ν i).map (C i)) ⟨ε/2, by positivity⟩ := by
    rw [show (U i).map (C i) = layerPhysicalNoisyLaw i (fun a => Ψ i a.1 a.2) ε (ν i) from
      physicalNoisyInputLaw_map_coordinates i _ ε (ν i)]
    exact layerPhysicalNoisyLaw_eq_smoothed i _ (horth i) ε hε (ν i)
  have hpi : (Measure.pi U).map (fun x i => C i (x i)) =
      Measure.pi (fun i => smoothedLayerLaw (fun a => u a*2)
        ((ν i).map (C i)) ⟨ε/2, by positivity⟩) := by
    rw [Measure.pi_map_pi (fun i => (hC i).aemeasurable)]
    congr 1
    funext i
    exact hmeasure i
  have htri : Measurable (triangularOutput (fun a => u a*2) (fun a => w a*2)
      (fun t => physicalCrossLayerMap u w H Ψ Φ j t t)
      (fun t => physicalHigherLayerShift (m := n) u w H Ψ Φ j t)) := by
    unfold triangularOutput layerRestriction
    have hs (t : Fin L) := physicalHigherLayerShift_measurable (m := n) u w H Ψ Φ j t
    fun_prop
  unfold physicalCrossOutputLaw triangularReceiverJoint
  rw [← hpi, Measure.map_map (measurable_const.prodMk htri) (by fun_prop)]
  congr 1
  funext x
  congr 1
  have hpoint := physicalCross_eq_triangular (m := n) u w H Ψ Φ j hz (fun i => C i (x i))
  have hrecon (i : Fin K) (q : Fin n) :
      (∑ t : Fin L, synthesize (Ψ i t) (C i (x i) t q)) = x i q := by
    exact layerFrame_reconstruct (fun a => Ψ i a.1 a.2) (horth i) (hspan i) (x i q)
  simp_rw [hrecon] at hpoint
  exact hpoint

open Lean in
run_cmd do
  for decl in #[``physicalNoisyInputLaw_probability, ``physicalNoisyInputLaw_map_coordinates,
      ``physicalCrossOutputLaw_eq_triangular] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
