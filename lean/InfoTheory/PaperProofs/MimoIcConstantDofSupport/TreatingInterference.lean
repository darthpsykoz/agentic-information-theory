import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinEnsemble
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TestRates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScore
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScoreAC
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization

/-! The operational treating-interference-as-noise bound in Lemma 9. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped ENNReal

variable {K M N : ℕ}

/-- One test per user suffices. The competing law is the product of the
two marginals of that user's actual input-output law. -/
theorem tin_achievable_of_scores (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    (P : ℝ) (hp : ∀ i, ∀ᵐ x ∂p i, ∑ a, ‖x a‖ ^ 2 ≤ P)
    (R : Fin K → ℝ)
    (hs : ∀ j, 0 < R j →
      let L := tinJointLaw H p j
      let Q := (L.map Prod.fst).prod (L.map Prod.snd)
      ∃ f : (Fin M → ℂ) × (Fin N → ℂ) → ℝ, Measurable f ∧ Integrable f L ∧
        (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q) ≤ 1 ∧ R j < ∫ x, f x ∂L) :
    mimoRateAchievable H P R := by
  intro ε hε
  have he : 0 < ε / (K + 1 : ℝ) := by positivity
  have ht (j : Fin K) := eventually_rate_test (tinJointLaw H p j)
    (((tinJointLaw H p j).map Prod.fst).prod ((tinJointLaw H p j).map Prod.snd))
    (R j) _ he (hs j)
  filter_upwards [Filter.eventually_all.mpr ht] with n hn
  choose m hm hr hS using hn
  choose S hS htest using hS
  exact tin_block_feasible H p P hp R ε hε m hm hr S hS htest


/-- Lemma 9. Bounded independent inputs, the physical coherent Gaussian
channel, and one measurable decoder per receiver. A nonpositive rate
always uses one message, even when that user's mutual information is zero. -/
theorem treating_interference_as_noise (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    (P : ℝ) (hp : ∀ i, ∀ᵐ x ∂p i, ∑ a, ‖x a‖ ^ 2 ≤ P)
    (R : Fin K → ℝ)
    (hR : ∀ j, 0 < R j → ENNReal.ofReal (R j) < jointMutualInformation (tinJointLaw H p j)) :
    mimoRateAchievable H P R := by
  apply tin_achievable_of_scores H p P hp R
  intro j hj
  let L := tinJointLaw H p j
  let Q := (L.map Prod.fst).prod (L.map Prod.snd)
  by_cases hac : L ≪ Q
  · exact exists_information_score_of_ac L Q (R j) (hR j hj) hac
  · exact exists_information_score_of_not_ac L Q (R j) hac


run_cmd do
  for result in #[``tin_achievable_of_scores, ``treating_interference_as_noise] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
