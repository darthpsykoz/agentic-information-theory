import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy

/-! Conditional reference entropy as conditional Lebesgue differential entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal ProbabilityTheory

/-- A finite conditional KL against a positive reference density identifies
conditional reference entropy with the integral of the canonical RN entropies. -/
theorem conditionalReferenceEntropy_eq_canonical_integral {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (η Q : Measure X) [SigmaFinite η] [IsProbabilityMeasure Q]
    (q : X → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (hcost : Integrable (fun x => -Real.log (q x)) P.snd)
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    conditionalReferenceEntropy P Q (fun x => -Real.log (q x)) =
      ∫ γ, canonicalDensityEntropy η (P.condKernel γ) ∂P.fst := by
  have hm := conditionalReferenceKL_kernel_measurable P Q
  have hi : (∫⁻ γ, klDiv (P.condKernel γ) Q ∂P.fst) ≠ ⊤ := by
    rw [← conditionalReferenceKL_eq_lintegral]
    exact hfinite
  have hfin : ∀ᵐ γ ∂P.fst, klDiv (P.condKernel γ) Q ≠ ⊤ :=
    (ae_lt_top hm hi).mono fun _ h => h.ne
  have hP : Integrable (fun z : Γ × X => -Real.log (q z.2)) (P.fst ⊗ₘ P.condKernel) := by
    rw [Measure.disintegrate]
    exact (integrable_map_measure (hq.log.neg).aestronglyMeasurable measurable_snd.aemeasurable).mp hcost
  have hci : ∀ᵐ γ ∂P.fst, Integrable (fun x => -Real.log (q x)) (P.condKernel γ) :=
    (Measure.integrable_compProd_iff hP.aestronglyMeasurable).mp hP |>.1
  have hQac : Q ≪ η := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hqc : Measurable (fun x => -Real.log (q x)) := by fun_prop
  rw [conditionalReferenceEntropy_eq_kernel_integral P Q (fun x => -Real.log (q x)) hqc hcost hfinite]
  apply integral_congr_ae
  filter_upwards [hfin,hci] with γ hγ hcostγ
  have hμac : P.condKernel γ ≪ η := (klDiv_ne_top_iff.mp hγ).1.trans hQac
  let g := fun x => ((P.condKernel γ).rnDeriv η x).toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv (P.condKernel γ) η).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hμ := canonicalDensity_representation η (P.condKernel γ) hμac
  have hh := reference_density_entropy η g q hg hq hg0 hq0 (P.condKernel γ) Q hμ hQ hγ hcostγ
  exact hh.2.symm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalReferenceEntropy_eq_canonical_integral).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalReferenceEntropy_eq_canonical_integral depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
