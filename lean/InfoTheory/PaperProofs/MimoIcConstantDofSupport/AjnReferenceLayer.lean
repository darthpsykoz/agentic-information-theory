import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnConditionalBridge

/-! Conditional AJN layer with explicit positive reference densities. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- The uncentered AJN conditional layer for arbitrary strictly positive
reference densities. All reference/differential entropy identifications follow
from finite KL and cross-cost integrability, not separate hypotheses. -/
theorem ajn_reference_conditional_layer {k j r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (Q : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (Q i)]
    (T : Fin j → Measure (Fin s → ℝ)) [∀ t, IsProbabilityMeasure (T t)]
    (qi : Fin k → (Fin r → ℝ) → ℝ) (qo : Fin j → (Fin s → ℝ) → ℝ)
    (hqi : ∀ i, Measurable (qi i)) (hqo : ∀ t, Measurable (qo t))
    (hqi0 : ∀ i x, 0 < qi i x) (hqo0 : ∀ t y, 0 < qo t y)
    (hQ : ∀ i, Q i = volume.withDensity (fun x => ENNReal.ofReal (qi i x)))
    (hT : ∀ t, T t = volume.withDensity (fun y => ENNReal.ofReal (qo t y)))
    (hici : ∀ i, Integrable (fun x => -Real.log (qi i x)) (R i).snd)
    (hico : ∀ t, Integrable (fun y => -Real.log (qo t y)) (usersOutputJoint R (L t)).snd)
    (hKi : ∀ i, conditionalReferenceKL (R i) (Q i) ≠ ⊤)
    (hKo : ∀ t, conditionalReferenceKL (usersOutputJoint R (L t)) (T t) ≠ ⊤)
    (hadmit : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst),
      ∀ i, AjnAdmissible ((R i).condKernel (γ i))) :
    (∑ i, d i * conditionalReferenceEntropy (R i) (Q i) (fun x => -Real.log (qi i x))) ≤
      ajnLayerConstant L d c hgeom hAJN +
        ∑ t, c t * conditionalReferenceEntropy (usersOutputJoint R (L t)) (T t)
          (fun y => -Real.log (qo t y)) := by
  let μ : Measure (Fin k → Γ) := Measure.pi fun i => (R i).fst
  have hin : ∀ᵐ γ ∂μ, ∀ i,
      referenceMeasureEntropy ((R i).condKernel (γ i)) (Q i) (fun x => -Real.log (qi i x)) =
        ajnDifferentialEntropy ((R i).condKernel (γ i)) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (measurePreserving_eval (fun i => (R i).fst) i).quasiMeasurePreserving.ae
      (conditionalReferenceEntropy_ae_ajn (R i) (Q i) (qi i) (hqi i) (hqi0 i)
        (hQ i) (hici i) (hKi i))
  have hout : ∀ᵐ γ ∂μ, ∀ t,
      referenceMeasureEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t)) (T t)
        (fun y => -Real.log (qo t y)) =
        ajnDifferentialEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t)) := by
    apply Filter.eventually_all.mpr
    intro t
    let J := usersOutputJoint R (L t)
    have hL : Measurable (L t) := (L t).continuous_of_finiteDimensional.measurable
    haveI : IsProbabilityMeasure J := usersOutputJoint_probability R (L t) hL
    have hfst : J.fst = μ := by
      rw [show J = usersOutputJoint R (L t) from rfl, usersOutputJoint_disintegrate R (L t) hL]
      haveI : IsMarkovKernel ((usersProductKernel (fun i => (R i).condKernel)).map (L t)) :=
        Kernel.IsMarkovKernel.map _ hL
      exact Measure.fst_compProd _ _
    have hb := conditionalReferenceEntropy_ae_ajn J (T t) (qo t) (hqo t) (hqo0 t)
      (hT t) (hico t) (hKo t)
    rw [hfst] at hb
    have hk := usersOutputJoint_condKernel R (L t) hL
    filter_upwards [hb,hk] with γ hγ hkernel
    rw [hkernel, Kernel.map_apply _ hL] at hγ
    exact hγ
  exact ajn_conditional_layer L d c hgeom hAJN R Q T
    (fun i x => -Real.log (qi i x)) (fun t y => -Real.log (qo t y))
    (fun i => (hqi i).log.neg) (fun t => (hqo t).log.neg) hici hico hKi hKo hadmit hin hout

open Lean in
run_cmd do
  for decl in #[``ajn_reference_conditional_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
