import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianComparison
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Stochastic ordering through a coupling of Poisson shape indices. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem rician_poisson_mixture {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (t : ℝ) :
    ricianMeasure K r (Ioi t) = ∫⁻ n : ℕ,
      gammaMeasure ((n:ℝ)+1) r (Ioi t) ∂poissonMeasure ⟨K,hk⟩ := by
  rw [← lintegral_indicator_one measurableSet_Ioi,
    rician_integral_mixture hk hr (f := (Ioi t).indicator 1) (measurable_one.indicator measurableSet_Ioi),
    lintegral_countable']
  apply tsum_congr
  intro n
  rw [lintegral_indicator_one measurableSet_Ioi,mul_comm]
  exact congrArg (fun y => gammaMeasure ((n:ℝ)+1) r (Ioi t) * y)
    (poissonMeasure_singleton ⟨K,hk⟩ n).symm

theorem rician_survival_of_rate_le {K₁ K₂ r₁ r₂ : ℝ}
    (hk₂ : 0 ≤ K₂) (hk : K₂ ≤ K₁) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (t : ℝ) (ht : 0 ≤ t) :
    ricianMeasure K₂ r₂ (Ioi t) ≤ ricianMeasure K₁ r₁ (Ioi t) := by
  let A : ℝ≥0 := ⟨K₂,hk₂⟩
  let B : ℝ≥0 := ⟨K₁-K₂,sub_nonneg.mpr hk⟩
  have he : (⟨K₁,hk₂.trans hk⟩ : ℝ≥0) = A+B := by
    ext
    change K₁ = K₂ + (K₁-K₂)
    ring
  rw [rician_poisson_mixture hk₂ (hr₁.trans_le hr),
    rician_poisson_mixture (hk₂.trans hk) hr₁,he,← poissonMeasure_conv_poissonMeasure,
    Measure.lintegral_conv (measurable_of_countable _)]
  apply lintegral_mono
  intro n
  have hh := lintegral_mono (μ := poissonMeasure B)
    (f := fun _ : ℕ => gammaMeasure ((n:ℝ)+1) r₂ (Ioi t))
    (g := fun q : ℕ => gammaMeasure (((n+q:ℕ):ℝ)+1) r₁ (Ioi t))
    (fun q => gamma_survival_of_rate_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q])
      hr₁ hr t ht)
  simpa only [lintegral_const,measure_univ,mul_one] using hh

theorem rician_survival_iff {K₁ K₂ m₁ m₂ : ℝ}
    (hk₂ : 0 ≤ K₂) (hk : K₂ < K₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∀ t ≥ 0, ricianMeasure K₂ ((K₂+1)/m₂) (Ioi t) ≤
      ricianMeasure K₁ ((K₁+1)/m₁) (Ioi t)) ↔ (K₁+1)/(K₂+1)*m₂ ≤ m₁ := by
  have hk₁ := hk₂.trans hk.le
  have he : (K₁+1)/m₁ ≤ (K₂+1)/m₂ ↔ (K₁+1)/(K₂+1)*m₂ ≤ m₁ := by
    rw [div_le_div_iff₀ hm₁ hm₂,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < K₂+1),
      mul_comm m₁]
  rw [← he]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨t,ht,hw⟩ := rician_survival_failure hk₁ hk₂ (div_pos (by positivity) hm₂) hn
    exact hw.not_ge (h t ht)
  · exact rician_survival_of_rate_le hk₂ hk.le (div_pos (by positivity) hm₁)


run_cmd do
  for result in #[``rician_poisson_mixture, ``rician_survival_of_rate_le, ``rician_survival_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
