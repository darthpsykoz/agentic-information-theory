import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnSmoothedLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedOutputBound

/-! AJN with conditioning-dependent shifts and conditioning coarsening. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- Finite coordinate second moments survive a measurable shift with finite
second moments under the conditioning marginal. -/
theorem conditionalTranslate_coordinate_sq {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}
    (P : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure P]
    (b : Γ → Fin n → ℝ) (hb : Measurable b)
    (hP : ∀ i, Integrable (fun z => (z.2 i)^2) P)
    (hb2 : ∀ i, Integrable (fun γ => (b γ i)^2) P.fst) :
    ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate P b) := by
  intro i
  have hf : Measurable (fun z : Γ × (Fin n → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun z : Γ × (Fin n → ℝ) => (z.2 i)^2) _ from (by fun_prop)) hf.aemeasurable).mpr
  have hbs : Integrable (fun z : Γ × (Fin n → ℝ) => (b z.1 i)^2) P := by
    exact (integrable_map_measure (show AEStronglyMeasurable (fun γ => (b γ i)^2) _ from
      (by fun_prop)) measurable_fst.aemeasurable).mp (hb2 i)
  have hx : MemLp (fun z : Γ × (Fin n → ℝ) => z.2 i) 2 P :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hP i)
  have hy : MemLp (fun z : Γ × (Fin n → ℝ) => b z.1 i) 2 P :=
    (memLp_two_iff_integrable_sq (((measurable_pi_apply i).comp (hb.comp measurable_fst)).aestronglyMeasurable)).mpr hbs
  exact (hx.add hy).integrable_sq

/-- AJN for smoothed independent users, with arbitrary measurable shifts
and coarsening of each output's conditioning variable. -/
theorem ajn_smoothed_shifted_layer {k j r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ i a, Integrable (fun p => (p.2 a)^2) (R i))
    (b : Fin j → (Fin k → Γ) → Fin s → ℝ) (hb : ∀ t, Measurable (b t))
    (f : Fin j → (Fin k → Γ) → Δ) (hf : ∀ t, Measurable (f t))
    (hb2 : ∀ t a, Integrable (fun γ => (b t γ a)^2)
      (usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) (L t)).fst) :
    (∑ i, d i * conditionalReferenceEntropy (varianceSmoothedJoint (R i) v)
      (vectorGaussian (0 : Fin r → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
    ajnLayerConstant L d c hgeom hAJN +
      ∑ t, c t * conditionalReferenceEntropy
        ((conditionalTranslate (usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) (L t))
          (b t)).map (Prod.map (f t) id))
        (vectorGaussian (0 : Fin s → ℝ) 1)
        (fun y => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 y)) := by
  let S : Fin k → Measure (Γ × (Fin r → ℝ)) := fun i => varianceSmoothedJoint (R i) v
  haveI : ∀ i, IsProbabilityMeasure (S i) := fun _ => inferInstance
  let O : Fin j → Measure ((Fin k → Γ) × (Fin s → ℝ)) := fun t => usersOutputJoint S (L t)
  haveI : ∀ t, IsProbabilityMeasure (O t) := fun t =>
    usersOutputJoint_probability S (L t) (L t).continuous_of_finiteDimensional.measurable
  have hSm (i : Fin k) (a : Fin r) : Integrable (fun p => (p.2 a)^2) (S i) :=
    varianceJoint_coordinate_sq_integrable (R i) v a (hR i a)
  have hO (t : Fin j) (a : Fin s) : Integrable (fun p => (p.2 a)^2) (O t) := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin s → ℝ => (x a)^2) _ from
      (show Measurable (fun x : Fin s → ℝ => (x a)^2) by fun_prop).aestronglyMeasurable) measurable_snd.aemeasurable).mp
    exact usersOutputJoint_coordinate_sq S (L t) hSm a
  have hbound (t : Fin j) := usersSmoothedOutput_joint_bound R v hv (L t) (hgeom.2.2.2.2.2.1 t)
  have hK (t : Fin j) : conditionalReferenceKL (O t) (vectorGaussian (0 : Fin s → ℝ) 1) ≠ ⊤ := by
    obtain ⟨B,hB,hdom⟩ := hbound t
    exact conditionalReferenceKL_standard_ne_top_of_joint_bound (O t) B hB hdom (hO t)
  have hrate := ajn_smoothed_conditional_layer L d c hgeom hAJN R v hv hR hK
  refine hrate.trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro t ht
  obtain ⟨B,hB,hdom⟩ := hbound t
  apply mul_le_mul_of_nonneg_left ?_ (hgeom.2.2.2.2.1 t)
  exact conditional_shift_coarsen_entropy (O t) (b t) (hb t) (f t) (hf t) B hB hdom
    (hO t) (conditionalTranslate_coordinate_sq (O t) (b t) (hb t) (hO t) (hb2 t))

open Lean in
run_cmd do
  for decl in #[``conditionalTranslate_coordinate_sq, ``ajn_smoothed_shifted_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
