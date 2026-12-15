import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnReferenceBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnUncentered

/-! Almost-sure identification of Gaussian-reference and AJN entropies. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- An absolutely continuous finite law is represented by its real-valued
canonical density. -/
theorem ajnDensity_representation {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) : μ = volume.withDensity (fun x => ENNReal.ofReal (ajnDensity μ x)) := by
  calc
    μ = volume.withDensity (μ.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq μ volume hμ).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top μ (volume : Measure (Fin n → ℝ))] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm

/-- Finite conditional reference KL and integrable reference cost imply the
conditional reference and AJN entropies agree almost everywhere. -/
theorem conditionalReferenceEntropy_ae_ajn {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}
    (P : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure P]
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (q : (Fin n → ℝ) → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (hcost : Integrable (fun x => -Real.log (q x)) P.snd)
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    ∀ᵐ γ ∂P.fst, referenceMeasureEntropy (P.condKernel γ) Q (fun x => -Real.log (q x)) =
      ajnDifferentialEntropy (P.condKernel γ) := by
  have hm := conditionalReferenceKL_kernel_measurable P Q
  have hi : (∫⁻ γ, klDiv (P.condKernel γ) Q ∂P.fst) ≠ ⊤ := by
    rw [← conditionalReferenceKL_eq_lintegral]
    exact hfinite
  have hfin : ∀ᵐ γ ∂P.fst, klDiv (P.condKernel γ) Q ≠ ⊤ :=
    (ae_lt_top hm hi).mono fun _ h => h.ne
  have hP : Integrable (fun z : Γ × (Fin n → ℝ) => -Real.log (q z.2))
      (P.fst ⊗ₘ P.condKernel) := by
    rw [Measure.disintegrate]
    exact (integrable_map_measure (hq.log.neg).aestronglyMeasurable measurable_snd.aemeasurable).mp hcost
  have hci : ∀ᵐ γ ∂P.fst, Integrable (fun x => -Real.log (q x)) (P.condKernel γ) :=
    (Measure.integrable_compProd_iff hP.aestronglyMeasurable).mp hP |>.1
  have hQac : Q ≪ (volume : Measure (Fin n → ℝ)) := by
    rw [hQ]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hfin,hci] with γ hγ hcostγ
  have hμac : P.condKernel γ ≪ (volume : Measure (Fin n → ℝ)) :=
    (klDiv_ne_top_iff.mp hγ).1.trans hQac
  have hg : Measurable (ajnDensity (P.condKernel γ)) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  exact (ajnEntropy_eq_reference_of_density (P.condKernel γ) Q (ajnDensity (P.condKernel γ)) q
    hg hq (fun _ => ENNReal.toReal_nonneg) hq0 (ajnDensity_representation _ hμac)
    hQ hγ hcostγ).symm

open Lean in
run_cmd do
  for decl in #[``ajnDensity_representation, ``conditionalReferenceEntropy_ae_ajn] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
