import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianDerivative
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianSurvival

/-! Rician order from the signed derivative of the shortfall integral. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Set Filter MeasureTheory
open scoped Topology

theorem rician_truncation_identity {K m t : ℝ} (hk : 0 ≤ K) (hm : 0 < m) (ht : 0 ≤ t) :
    (∫ x, min x t ∂ricianMeasure K ((K+1)/m)) = t - ricShortfall m t K := by
  let r := (K+1)/m
  have hr : 0 < r := by unfold r; positivity
  have hp := rician_probability hk hr
  have hi : Integrable (fun x => min x t) (ricianMeasure K r) :=
    (rician_mean hk hr).1.inf (integrable_const _)
  have he : (∫ x, t - min x t ∂ricianMeasure K r) = ricShortfall m t K := by
    rw [ricShortfall, intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc,
      ricianMeasure,integral_withDensity_eq_integral_toReal_smul (measurable_ricianPDF _ _)
        (finite_ricianPDF _ _)]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hn|hx
    · simp [ricianPDF,hn.not_ge,hn.not_gt]
    · rw [smul_eq_mul,ricianPDF_real hk hr hx.le]
      by_cases hxt : x ≤ t
      · rw [indicator_of_mem (show x ∈ Ioc 0 t from ⟨hx,hxt⟩),min_eq_left hxt,mul_comm]
      · rw [indicator_of_notMem (show x ∉ Ioc 0 t from fun h => hxt h.2),
          min_eq_right (le_of_not_ge hxt),sub_self,mul_zero]
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at he
  rw [← he,sub_sub_cancel]

theorem survival_truncation_mono (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (ho : ∀ x ≥ 0, μ (Ioi x) ≤ ν (Ioi x)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, min x t ∂μ) ≤ ∫ x, min x t ∂ν := by
  have hd (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Antitone (fun x => ρ.real (Ioi x)) :=
    fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  rw [integral_min_eq_integral_survival μ hμ ht,integral_min_eq_integral_survival ν hν ht]
  exact intervalIntegral.integral_mono_on ht (hd μ).intervalIntegrable (hd ν).intervalIntegrable
    fun x hx => ENNReal.toReal_mono (measure_ne_top _ _) (ho x hx.1)

theorem rician_truncation_iff {K₁ K₂ m₁ m₂ : ℝ}
    (hk₂ : 0 ≤ K₂) (hk : K₂ ≤ K₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∀ t > 0, (∫ x, min x t ∂ricianMeasure K₂ ((K₂+1)/m₂)) ≤
      ∫ x, min x t ∂ricianMeasure K₁ ((K₁+1)/m₁)) ↔ m₂ ≤ m₁ := by
  have hk₁ := hk₂.trans hk
  have hr₁ := div_pos (show 0 < K₁+1 by positivity) hm₁
  have hr₂ := div_pos (show 0 < K₂+1 by positivity) hm₂
  have hp₁ := rician_probability hk₁ hr₁
  have hp₂ := rician_probability hk₂ hr₂
  obtain ⟨hi,he⟩ := rician_mean_parameter hk₁ hm₁
  obtain ⟨hj,hf⟩ := rician_mean_parameter hk₂ hm₂
  constructor
  · intro h
    exact hf.ge.trans ((mean_order_of_truncation_order _ _ (rician_nonnegative _ _)
      (rician_nonnegative _ _) hi hj h).trans he.le)
  intro h t ht
  have hp := rician_probability hk₁ (div_pos (show 0 < K₁+1 by positivity) hm₂)
  apply le_trans _ (survival_truncation_mono _ _ (rician_nonnegative _ _) (rician_nonnegative _ _)
    (rician_survival_of_rate_le hk₁ le_rfl hr₁ (div_le_div_of_nonneg_left (by positivity) hm₂ h))
    ht.le)
  rw [rician_truncation_identity hk₂ hm₂ ht.le,rician_truncation_identity hk₁ hm₂ ht.le]
  exact sub_le_sub_left (rician_shortfall_antitone hm₂ ht.le hk₂ hk₁ hk) t


run_cmd do
  for result in #[``rician_truncation_identity, ``survival_truncation_mono, ``rician_truncation_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
