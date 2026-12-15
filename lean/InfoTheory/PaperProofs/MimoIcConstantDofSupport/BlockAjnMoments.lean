import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnCosts
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiverBlockKL

/-! Transporting shift moments from the original conditioning variables. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem smoothedBlockJoint_fst {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) :
    (smoothedBlockJoint R v).fst = R.fst := by
  unfold smoothedBlockJoint Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  change Measure.map (Prod.fst ∘ Prod.fst) _ = Measure.map Prod.fst R
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp

theorem blockPast_fst_fst {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E] {n : ℕ}
    (P : Measure (Γ × (Fin n → E))) (t : Fin n) :
    (blockPastJoint P t).fst.map Prod.fst = P.fst := by
  unfold blockPastJoint Measure.fst
  rw [Measure.map_map measurable_fst measurable_fst, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem usersOutput_fst {k r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    (usersOutputJoint R L).fst = Measure.pi (fun i => (R i).fst) := by
  unfold usersOutputJoint Measure.fst
  rw [Measure.map_map measurable_fst (measurable_id.prodMap L.continuous_of_finiteDimensional.measurable)]
  exact usersJoint_fst R

/-- Shift moments may be checked under the product of the original user
conditioning marginals, before adding noises or revealing past inputs. -/
theorem receiverCurrentShift_moments {k n r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (t : Fin n) (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : Measurable b)
    (a : Fin s) (h : Integrable (fun γ => (b γ t a)^2) (Measure.pi (fun i => (R i).fst))) :
    Integrable (fun γ => (receiverCurrentShift t b γ a)^2)
      (usersOutputJoint (fun i => varianceSmoothedJoint (latentPastJoint (R i) v t) v) L).fst := by
  let S := fun i => varianceSmoothedJoint (latentPastJoint (R i) v t) v
  haveI : ∀ i, IsProbabilityMeasure (S i) := fun _ => inferInstance
  have hs (i : Fin k) : (S i).fst.map Prod.fst = (R i).fst := by
    rw [show S i = varianceSmoothedJoint (latentPastJoint (R i) v t) v from rfl,
      ← smoothedBlockJoint_past_factor, blockPast_fst_fst, smoothedBlockJoint_fst]
  have hmap : (Measure.pi (fun i => (S i).fst)).map (fun γ i => (γ i).1) =
      Measure.pi (fun i => (R i).fst) := by
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp_rw [hs]
  rw [usersOutput_fst]
  have hm : Measurable (fun γ : Fin k → Γ => (b γ t a)^2) := by fun_prop
  have hf : Measurable (fun γ : Fin k → Γ × (Fin t.val → Fin r → ℝ) => fun i => (γ i).1) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp
  rwa [hmap]

open Lean in
run_cmd do
  for decl in #[``smoothedBlockJoint_fst, ``blockPast_fst_fst, ``usersOutput_fst, ``receiverCurrentShift_moments] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
