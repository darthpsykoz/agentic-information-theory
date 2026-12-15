import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnReferenceLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKLFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! Conditional AJN layer for Gaussian-smoothed finite-moment inputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- Coordinatewise square integrability implies finite vector second moment. -/
theorem coordinate_sq_integrable_norm_sq {n : ℕ} (μ : Measure (Fin n → ℝ))
    (h : ∀ i, Integrable (fun x => (x i)^2) μ) : Integrable (fun x => ‖x‖^2) μ := by
  have hm : MemLp (fun x : Fin n → ℝ => x) 2 μ := memLp_pi_iff.mpr fun i => by
    apply (memLp_two_iff_integrable_sq_norm (measurable_pi_apply i).aestronglyMeasurable).mpr
    simpa [Real.norm_eq_abs] using h i
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp hm

/-- Positive Gaussian smoothing gives AJN-admissible conditional inputs for
almost every conditioning value. -/
theorem varianceSmoothed_condKernel_ajn {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}
    (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (hv : v ≠ 0)
    (hR : ∀ i, Integrable (fun p => (p.2 i)^2) R) :
    ∀ᵐ γ ∂(varianceSmoothedJoint R v).fst,
      AjnAdmissible ((varianceSmoothedJoint R v).condKernel γ) := by
  have hfst : (varianceSmoothedJoint R v).fst = R.fst := by
    rw [varianceSmoothedJoint_eq_compProd, Measure.fst_compProd]
  rw [hfst]
  filter_upwards [varianceConditional_coordinate_sq_ae R v hR, varianceSmoothedJoint_condKernel R v] with γ hm he
  rw [he]
  let μ := varianceSmoothedConditional R v γ
  let g := varianceConditionalRealDensity R v γ
  have hg : Measurable g := (varianceSmoothedDensity_measurable R v γ).ennreal_toReal
  have hg0 (y) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    rw [show μ = varianceSmoothedConditional R v γ from rfl, varianceSmoothedConditional_eq_withDensity R v hv γ]
    congr 1
    funext y
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (varianceSmoothedDensity_le R v γ y))).symm
  have hac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hden := ajnDensity_eq_of_density μ g hg hg0 hμ
  refine ⟨hac, ?_, coordinate_sq_integrable_norm_sq μ hm⟩
  apply (varianceConditional_ajn_integrable R v hv γ).2.congr
  filter_upwards [hden] with y hy
  change g y * Real.log (1 + g y) = ajnDensity μ y * Real.log (1 + ajnDensity μ y)
  rw [hy]

/-- The input-tuple marginal of the independent user-pair joint law. -/
theorem usersJoint_snd {ι Γ E : Type*} [Fintype ι] [MeasurableSpace Γ] [MeasurableSpace E]
    (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)] :
    (usersJoint R).snd = Measure.pi (fun i => (R i).snd) := by
  unfold usersJoint Measure.snd
  rw [Measure.map_map measurable_snd (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι).measurable]
  exact Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)

/-- The output marginal of the user joint law is the linear image of the
product of the individual input marginals. -/
theorem usersOutputJoint_snd {ι Γ E F : Type*} [Fintype ι] [MeasurableSpace Γ]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)]
    (f : (ι → E) → F) (hf : Measurable f) :
    (usersOutputJoint R f).snd = (Measure.pi fun i => (R i).snd).map f := by
  unfold usersOutputJoint Measure.snd
  rw [Measure.map_map measurable_snd (measurable_id.prodMap hf)]
  change (usersJoint R).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd, ← Measure.snd, usersJoint_snd]
  rfl

/-- Linear outputs of finitely many independent users inherit finite
coordinate second moments from the input marginals. -/
theorem usersOutputJoint_coordinate_sq {k r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (hR : ∀ i a, Integrable (fun p => (p.2 a)^2) (R i)) (q : Fin s) :
    Integrable (fun y => (y q)^2) (usersOutputJoint R L).snd := by
  let ν : Fin k → Measure (Fin r → ℝ) := fun i => (R i).snd
  have hν (i : Fin k) (a : Fin r) : Integrable (fun x => (x a)^2) (ν i) := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin r → ℝ => (x a)^2) _ from
      (show Measurable (fun x : Fin r → ℝ => (x a)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr
    exact hR i a
  have hinput (i : Fin k) : MemLp (fun x : Fin r → ℝ => x) 2 (ν i) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (coordinate_sq_integrable_norm_sq (ν i) (hν i))
  have htuple : MemLp (fun x : Fin k → Fin r → ℝ => x) 2 (Measure.pi ν) := by
    apply memLp_pi_iff.mpr
    intro i
    exact (hinput i).comp_measurePreserving (measurePreserving_eval ν i)
  have hout := htuple.continuousLinearMap_comp L.toContinuousLinearMap
  have hq : Integrable (fun x : Fin k → Fin r → ℝ => (L x q)^2) (Measure.pi ν) :=
    ((memLp_pi_iff.mp hout) q).integrable_sq
  rw [usersOutputJoint_snd R L L.continuous_of_finiteDimensional.measurable]
  exact (integrable_map_measure (show AEStronglyMeasurable (fun y : Fin s → ℝ => (y q)^2) _ from
    (show Measurable (fun y : Fin s → ℝ => (y q)^2) by fun_prop).aestronglyMeasurable)
    L.continuous_of_finiteDimensional.measurable.aemeasurable).mpr hq

/-- The single-layer AJN inequality for independently Gaussian-smoothed
inputs. The only remaining analytic premise is finite conditional KL for
each linear output; input admissibility, input KL and all reference-cost
integrability follow from the original coordinate second moments. -/
theorem ajn_smoothed_conditional_layer {k j r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0) (hR : ∀ i a, Integrable (fun p => (p.2 a)^2) (R i))
    (hKo : ∀ t, conditionalReferenceKL
      (usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) (L t))
        (vectorGaussian (0 : Fin s → ℝ) 1) ≠ ⊤) :
    (∑ i, d i * conditionalReferenceEntropy (varianceSmoothedJoint (R i) v)
      (vectorGaussian (0 : Fin r → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
    ajnLayerConstant L d c hgeom hAJN +
      ∑ t, c t * conditionalReferenceEntropy
        (usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) (L t))
        (vectorGaussian (0 : Fin s → ℝ) 1)
        (fun y => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 y)) := by
  let S : Fin k → Measure (Γ × (Fin r → ℝ)) := fun i => varianceSmoothedJoint (R i) v
  let qi : (Fin r → ℝ) → ℝ := vectorGaussianPDF (0 : Fin r → ℝ) 1
  let qo : (Fin s → ℝ) → ℝ := vectorGaussianPDF (0 : Fin s → ℝ) 1
  haveI : ∀ i, IsProbabilityMeasure (S i) := fun _ => inferInstance
  have hqi : Measurable qi := by unfold qi vectorGaussianPDF; fun_prop
  have hqo : Measurable qo := by unfold qo vectorGaussianPDF; fun_prop
  have hqi0 (x) : 0 < qi x := by
    unfold qi vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hqo0 (x) : 0 < qo x := by
    unfold qo vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hSm (i : Fin k) (a : Fin r) : Integrable (fun p => (p.2 a)^2) (S i) :=
    varianceJoint_coordinate_sq_integrable (R i) v a (hR i a)
  have hci (i : Fin k) : Integrable (fun x => -Real.log (qi x)) (S i).snd := by
    apply standard_vector_gaussian_cost_integrable
    intro a
    exact (integrable_map_measure
      (show AEStronglyMeasurable (fun x : Fin r → ℝ => (x a)^2) _ from
        (show Measurable (fun x : Fin r → ℝ => (x a)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr (hSm i a)
  have hco (t : Fin j) : Integrable (fun x => -Real.log (qo x)) (usersOutputJoint S (L t)).snd := by
    haveI : IsProbabilityMeasure (usersOutputJoint S (L t)) :=
      usersOutputJoint_probability S (L t) (L t).continuous_of_finiteDimensional.measurable
    apply standard_vector_gaussian_cost_integrable
    exact usersOutputJoint_coordinate_sq S (L t) hSm
  have hAdmit : ∀ᵐ γ ∂Measure.pi (fun i => (S i).fst),
      ∀ i, AjnAdmissible ((S i).condKernel (γ i)) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (measurePreserving_eval (fun i => (S i).fst) i).quasiMeasurePreserving.ae
      (varianceSmoothed_condKernel_ajn (R i) v hv (hR i))
  apply ajn_reference_conditional_layer L d c hgeom hAJN S
    (fun _ => vectorGaussian (0 : Fin r → ℝ) 1) (fun _ => vectorGaussian (0 : Fin s → ℝ) 1)
    (fun _ => qi) (fun _ => qo) (fun _ => hqi) (fun _ => hqo)
    (fun _ => hqi0) (fun _ => hqo0) (fun _ => vectorGaussian_eq_withDensity _ (by norm_num))
    (fun _ => vectorGaussian_eq_withDensity _ (by norm_num)) hci hco
    (fun i => varianceSmoothedConditionalReferenceKL_standard_ne_top (R i) v hv (hR i)) hKo hAdmit

open Lean in
run_cmd do
  for decl in #[``coordinate_sq_integrable_norm_sq, ``varianceSmoothed_condKernel_ajn, ``usersJoint_snd, ``usersOutputJoint_snd, ``usersOutputJoint_coordinate_sq, ``ajn_smoothed_conditional_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
