import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalUsers

/-! Integrating a pointwise single-layer entropy inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- Reference entropy of a single probability law. -/
def referenceMeasureEntropy {X : Type*} [MeasurableSpace X]
    (μ Q : Measure X) (c : X → ℝ) : ℝ := (∫ x, c x ∂μ) - (klDiv μ Q).toReal

/-- Finite conditional KL and an integrable reference cost imply
integrability of the pointwise conditional reference entropies. -/
theorem conditionalReferenceEntropy_kernel_integrable {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
    (c : X → ℝ) (hc : Measurable c) (hci : Integrable c P.snd)
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    Integrable (fun γ => referenceMeasureEntropy (P.condKernel γ) Q c) P.fst := by
  obtain ⟨hk,_⟩ := conditionalReferenceKL_toReal_integral P Q hfinite
  have hcprod : Integrable (fun z : Γ × X => c z.2) (P.fst ⊗ₘ P.condKernel) := by
    rw [Measure.disintegrate]
    exact (integrable_map_measure hc.aestronglyMeasurable measurable_snd.aemeasurable).mp hci
  have hcmean : Integrable (fun γ => ∫ x, c x ∂P.condKernel γ) P.fst := by
    simpa [Measure.compProd] using hcprod.integral_compProd
  exact hcmean.sub hk

/-- A pointwise inequality for the actual product of conditional user laws,
and their measurable images, integrates with the same constant. The
pointwise hypothesis is intentionally explicit; it is the place where a
separate AJN theorem must be supplied. -/
theorem integrate_conditional_layer {ι κ Γ E F : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Γ] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)]
    (Q : ι → Measure E) [∀ i, IsProbabilityMeasure (Q i)]
    (T : κ → Measure F) [∀ j, IsProbabilityMeasure (T j)]
    (f : κ → (ι → E) → F) (hf : ∀ j, Measurable (f j))
    (ci : ι → E → ℝ) (co : κ → F → ℝ)
    (hci : ∀ i, Measurable (ci i)) (hco : ∀ j, Measurable (co j))
    (hici : ∀ i, Integrable (ci i) (R i).snd)
    (hico : ∀ j, Integrable (co j) (usersOutputJoint R (f j)).snd)
    (hKi : ∀ i, conditionalReferenceKL (R i) (Q i) ≠ ⊤)
    (hKo : ∀ j, conditionalReferenceKL (usersOutputJoint R (f j)) (T j) ≠ ⊤)
    (wi : ι → ℝ) (wo : κ → ℝ) (C : ℝ)
    (hpoint : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst),
      (∑ i, wi i * referenceMeasureEntropy ((R i).condKernel (γ i)) (Q i) (ci i)) ≤
      C + ∑ j, wo j * referenceMeasureEntropy
        ((Measure.pi fun i => (R i).condKernel (γ i)).map (f j)) (T j) (co j)) :
    (∑ i, wi i * conditionalReferenceEntropy (R i) (Q i) (ci i)) ≤
      C + ∑ j, wo j * conditionalReferenceEntropy (usersOutputJoint R (f j)) (T j) (co j) := by
  let μ : Measure (ι → Γ) := Measure.pi fun i => (R i).fst
  let inH (i : ι) (γ : ι → Γ) := referenceMeasureEntropy ((R i).condKernel (γ i)) (Q i) (ci i)
  let outH (j : κ) (γ : ι → Γ) := referenceMeasureEntropy
    ((Measure.pi fun i => (R i).condKernel (γ i)).map (f j)) (T j) (co j)
  have hi (i : ι) : Integrable (inH i) μ := by
    exact (measurePreserving_eval (fun i => (R i).fst) i).integrable_comp_of_integrable
      (conditionalReferenceEntropy_kernel_integrable (R i) (Q i) (ci i) (hci i) (hici i) (hKi i))
  have hiEq (i : ι) : (∫ γ, inH i γ ∂μ) = conditionalReferenceEntropy (R i) (Q i) (ci i) := by
    have h := conditionalReferenceEntropy_kernel_integrable (R i) (Q i) (ci i) (hci i) (hici i) (hKi i)
    calc
      _ = ∫ x, referenceMeasureEntropy ((R i).condKernel x) (Q i) (ci i) ∂(R i).fst := by
        have hmap : μ.map (fun γ => γ i) = (R i).fst :=
          (measurePreserving_eval (fun i => (R i).fst) i).map_eq
        have hmeas : AEStronglyMeasurable
            (fun x => referenceMeasureEntropy ((R i).condKernel x) (Q i) (ci i))
            (μ.map (fun γ => γ i)) := by
          rw [hmap]
          exact h.aestronglyMeasurable
        rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hmeas]
      _ = _ := by
        simpa [referenceMeasureEntropy] using
          (conditionalReferenceEntropy_eq_kernel_integral (R i) (Q i) (ci i) (hci i) (hici i) (hKi i)).symm

  have ho (j : κ) : Integrable (outH j) μ ∧
      (∫ γ, outH j γ ∂μ) = conditionalReferenceEntropy (usersOutputJoint R (f j)) (T j) (co j) := by
    let J := usersOutputJoint R (f j)
    haveI : IsProbabilityMeasure J := usersOutputJoint_probability R (f j) (hf j)
    have hfst : J.fst = μ := by
      rw [show J = usersOutputJoint R (f j) from rfl, usersOutputJoint_disintegrate R (f j) (hf j)]
      haveI : IsMarkovKernel ((usersProductKernel (fun i => (R i).condKernel)).map (f j)) :=
        Kernel.IsMarkovKernel.map _ (hf j)
      exact Measure.fst_compProd _ _
    have hk := conditionalReferenceEntropy_kernel_integrable J (T j) (co j) (hco j) (hico j) (hKo j)
    have heq := conditionalReferenceEntropy_eq_kernel_integral J (T j) (co j) (hco j) (hico j) (hKo j)
    have hae := usersOutputJoint_condKernel R (f j) (hf j)
    have hae' : (fun γ => referenceMeasureEntropy (J.condKernel γ) (T j) (co j)) =ᵐ[μ] outH j := by
      filter_upwards [hae] with γ hγ
      change referenceMeasureEntropy (J.condKernel γ) (T j) (co j) = _
      rw [hγ, Kernel.map_apply _ (hf j)]
      rfl
    rw [hfst] at hk heq
    refine ⟨hk.congr hae', ?_⟩
    rw [← integral_congr_ae hae']
    exact heq.symm
  have hleft : Integrable (fun γ => ∑ i, wi i * inH i γ) μ :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  have hright : Integrable (fun γ => C + ∑ j, wo j * outH j γ) μ :=
    (integrable_const _).add (integrable_finsetSum _ (fun j _ => (ho j).1.const_mul _))
  have h := integral_mono_ae hleft hright hpoint
  rw [integral_add (integrable_const _)
    (integrable_finsetSum _ (fun j _ => (ho j).1.const_mul _)),
    integral_finsetSum _ (fun i _ => (hi i).const_mul _),
    integral_finsetSum _ (fun j _ => (ho j).1.const_mul _)] at h
  simp only [integral_const_mul, hiEq, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] at h
  simpa only [(ho _).2] using h


open Lean in
run_cmd do
  for decl in #[``conditionalReferenceEntropy_kernel_integrable, ``integrate_conditional_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
