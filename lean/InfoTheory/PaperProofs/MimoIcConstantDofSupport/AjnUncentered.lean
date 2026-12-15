import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EntropyTranslation

/-! Centering the inputs of the cited AJN inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- AJN's centered formulation extends to arbitrary means by translation;
the same datum-dependent constant works. -/
theorem ajn_uncentered_pointwise {k j r s : ℕ}
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (μ : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hadmit : ∀ i, AjnAdmissible (μ i)) :
    (∑ i, d i * ajnDifferentialEntropy (μ i)) ≤ ajnLayerConstant L d c hgeom hAJN +
      ∑ t, c t * ajnDifferentialEntropy ((Measure.pi μ).map (L t)) := by
  let b : Fin k → Fin r → ℝ := fun i => -(∫ x, x ∂μ i)
  let ν : Fin k → Measure (Fin r → ℝ) := fun i => (μ i).map (fun x => x+b i)
  haveI : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun x : Fin r → ℝ => x+b i)).aemeasurable).mpr inferInstance
  have hν (i : Fin k) : AjnCenteredAdmissible (ν i) ∧
      ajnDifferentialEntropy (ν i) = ajnDifferentialEntropy (μ i) := by
    exact ajn_center_law (μ i) (hadmit i)
  have hC := Classical.choose_spec (hAJN k j r s L d c hgeom) ν (fun i => (hν i).1)
  have hOutput (t : Fin j) : ajnDifferentialEntropy ((Measure.pi ν).map (L t)) =
      ajnDifferentialEntropy ((Measure.pi μ).map (L t)) := by
    rw [show (Measure.pi ν).map (L t) =
      ((Measure.pi μ).map (L t)).map (fun y => y + L t b) from
        translated_pi_linear μ b (L t) (L t).continuous_of_finiteDimensional.measurable]
    unfold ajnDifferentialEntropy ajnDensity
    rw [translated_density_entropy]
  simpa only [ajnLayerConstant, (hν _).2, hOutput] using hC

/-- Translation removes the zero-mean restriction from the conditional layer
while keeping the same datum-dependent constant. -/
theorem ajn_conditional_layer {k j r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (Q : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (Q i)]
    (T : Fin j → Measure (Fin s → ℝ)) [∀ t, IsProbabilityMeasure (T t)]
    (ci : Fin k → (Fin r → ℝ) → ℝ) (co : Fin j → (Fin s → ℝ) → ℝ)
    (hci : ∀ i, Measurable (ci i)) (hco : ∀ t, Measurable (co t))
    (hici : ∀ i, Integrable (ci i) (R i).snd)
    (hico : ∀ t, Integrable (co t) (usersOutputJoint R (L t)).snd)
    (hKi : ∀ i, conditionalReferenceKL (R i) (Q i) ≠ ⊤)
    (hKo : ∀ t, conditionalReferenceKL (usersOutputJoint R (L t)) (T t) ≠ ⊤)
    (hadmit : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst),
      ∀ i, AjnAdmissible ((R i).condKernel (γ i)))
    (hin : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst), ∀ i,
      referenceMeasureEntropy ((R i).condKernel (γ i)) (Q i) (ci i) =
        ajnDifferentialEntropy ((R i).condKernel (γ i)))
    (hout : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst), ∀ t,
      referenceMeasureEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t)) (T t) (co t) =
        ajnDifferentialEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t))) :
    (∑ i, d i * conditionalReferenceEntropy (R i) (Q i) (ci i)) ≤
      ajnLayerConstant L d c hgeom hAJN +
        ∑ t, c t * conditionalReferenceEntropy (usersOutputJoint R (L t)) (T t) (co t) := by
  apply integrate_conditional_layer R Q T (fun t => L t)
    (fun t => (L t).continuous_of_finiteDimensional.measurable) ci co hci hco hici hico hKi hKo d c (ajnLayerConstant L d c hgeom hAJN)
  filter_upwards [hadmit,hin,hout] with γ hγ hi ho
  let μ : Fin k → Measure (Fin r → ℝ) := fun i => (R i).condKernel (γ i)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => inferInstance
  have h := ajn_uncentered_pointwise L d c hgeom hAJN μ hγ
  simpa only [hi,ho] using h

open Lean in
run_cmd do
  for decl in #[``ajn_uncentered_pointwise, ``ajn_conditional_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
