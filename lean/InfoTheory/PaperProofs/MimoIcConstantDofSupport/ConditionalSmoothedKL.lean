import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceKL

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- An integrable pointwise upper bound for the conditional divergences gives
finite conditional reference cost. The bound is integrated against the actual
smoothed joint law. -/
theorem varianceSmoothedConditionalReferenceKL_ne_top_of_bound
    (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (c : (Fin n → ℝ) → ℝ) (hc : Measurable c)
    (hint : Integrable (fun p : Γ × (Fin n → ℝ) => c p.2) (varianceSmoothedJoint R v))
    (hbound : ∀ᵐ γ ∂R.fst, klDiv (varianceSmoothedConditional R v γ) Q ≤
      ∫⁻ y, ENNReal.ofReal (c y) ∂varianceSmoothedConditional R v γ) :
    conditionalReferenceKL (varianceSmoothedJoint R v) Q ≠ ⊤ := by
  have hfst : (varianceSmoothedJoint R v).fst = R.fst := by
    rw [varianceSmoothedJoint_eq_compProd, Measure.fst_compProd]
  have heq := varianceSmoothedJoint_condKernel R v
  rw [conditionalReferenceKL_eq_lintegral, hfst]
  have hle : (∫⁻ γ, klDiv ((varianceSmoothedJoint R v).condKernel γ) Q ∂R.fst) ≤
      ∫⁻ γ, ∫⁻ y, ENNReal.ofReal (c y) ∂varianceSmoothedConditional R v γ ∂R.fst := by
    apply lintegral_mono_ae
    filter_upwards [heq, hbound] with γ heqγ hγ
    rwa [heqγ]
  apply ne_top_of_le_ne_top _ hle
  have h := hint.lintegral_lt_top
  rw [varianceSmoothedJoint_eq_compProd, Measure.lintegral_compProd] at h
  · exact h.ne
  · exact (hc.comp measurable_snd).ennreal_ofReal

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``varianceSmoothedConditionalReferenceKL_ne_top_of_bound).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "varianceSmoothedConditionalReferenceKL_ne_top_of_bound depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
