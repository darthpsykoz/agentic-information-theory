import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianTruncation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianDerivative
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BesselShifts
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianSurvival
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianComparison
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianDensity
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ReverseLaplace
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NakagamiTruncation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.DensityCrossing
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Nakagami
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianDegradation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.LessNoisy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashLikelihood
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashCircular
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashLimits
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NestedFlash
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MoreCapable
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalConverse
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteMesh
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridConditional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

/-! Stochastic-order proofs and limit arguments for fading broadcast channels. -/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The normalized difference of the two truncation probes in the nested flash proof. -/
noncomputable def nestedFlashRamp (a width s : ℝ) : ℝ :=
  (min s (a+width) - min s a) / width

private theorem ramp_bound {a width s : ℝ} (hw : 0 < width) :
    nestedFlashRamp a width s ∈ Set.Icc 0 1 := by
  unfold nestedFlashRamp
  constructor
  · exact div_nonneg (sub_nonneg.mpr (min_le_min_left _ (by linarith))) hw.le
  · rw [div_le_one hw]
    rcases le_total s a with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h]
      linarith [min_le_right s (a+width)]

/-- The stochastic implication in Theorem 1(c) → (d): comparison of all
positive-threshold nested flash limit probes forces comparison of strict
survival probabilities, including the atom-sensitive threshold zero. -/
theorem survival_order_of_nestedFlashRamps (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcmp : ∀ a > 0, ∀ width > 0,
      (∫ s, nestedFlashRamp a width s ∂μ₂) ≤ ∫ s, nestedFlashRamp a width s ∂μ₁)
    {a : ℝ} (ha : 0 ≤ a) : μ₂ (Set.Ioi a) ≤ μ₁ (Set.Ioi a) := by
  let δ (n : ℕ) := 1 / ((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) (s : ℝ) := nestedFlashRamp (a+δ n) (δ n) s
  let G := (Set.Ioi a).indicator (fun _ : ℝ => (1 : ℝ))
  have hpoint (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (G s)) := by
    apply tendsto_const_nhds.congr'
    by_cases h : a < s
    · have hsmall : ∀ᶠ n in atTop, δ n < (s-a)/2 :=
        hlim.eventually_lt_const (by linarith)
      filter_upwards [hsmall] with n hn
      have he : a+δ n+δ n ≤ s := by linarith
      have hs : a+δ n ≤ s := by linarith [hδ n]
      simp [F, nestedFlashRamp, G, Set.indicator_apply, h, min_eq_right he, min_eq_right hs,
        hδ n |>.ne']
    · apply Eventually.of_forall
      intro n
      have hs : s ≤ a+δ n := by linarith [le_of_not_gt h, hδ n]
      have he : s ≤ a+δ n+δ n := by linarith [hδ n]
      simp [F, nestedFlashRamp, G, Set.indicator_apply, h, le_of_not_gt h, min_eq_left he, min_eq_left hs]
  have hint (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      Tendsto (fun n => ∫ s, F n s ∂μ) atTop (𝓝 (μ (Set.Ioi a)).toReal) := by
    have hG : (∫ s, G s ∂μ) = (μ (Set.Ioi a)).toReal := by
      simp [G, integral_indicator measurableSet_Ioi, Measure.real, smul_eq_mul]
    rw [← hG]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ (fun s => ?_))
      (ae_of_all _ hpoint)
    · exact (show Continuous (F n) by unfold F nestedFlashRamp; fun_prop).aestronglyMeasurable
    · have hb := ramp_bound (a := a+δ n) (s := s) (hδ n)
      simpa [F, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have hreal := le_of_tendsto_of_tendsto' (hint μ₂) (hint μ₁)
    (fun n => hcmp _ (by linarith [hδ n]) _ (hδ n))
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ₂ _) (measure_ne_top μ₁ _)).mp hreal

/-- The receiver-capacity term in Theorem 6 has the stated high-SNR expansion
for positive gains with integrable first moment and negative logarithm. -/
theorem highSnrCapacityOffset (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ s ∂μ, 0 < s) (hfirst : Integrable id μ)
    (hlog : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) μ) :
    Tendsto (fun P : ℝ => (∫ s, Real.log (1+s*P) ∂μ) - Real.log P) atTop
      (𝓝 (∫ s, Real.log s ∂μ)) := by
  have hbound (P : ℝ) (hP : 1 ≤ P) :
      ∀ᵐ s ∂μ, ‖Real.log (s+1/P)‖ ≤ s + max (Real.log (1/s)) 0 := by
    filter_upwards [hpos] with s hs
    have hP₀ : 0 < P := by linarith
    have ht : 0 < s + 1/P := by positivity
    rw [Real.norm_eq_abs, abs_le, one_div, Real.log_inv]
    constructor
    · have hm := Real.log_le_log hs (le_add_of_nonneg_right (by positivity : 0 ≤ 1/P))
      linarith [le_max_left (-Real.log s) 0]
    · have h := Real.log_le_sub_one_of_pos ht
      linarith [(div_le_one hP₀).mpr hP, le_max_right (-Real.log s) 0]
  have hmeas (P : ℝ) : AEStronglyMeasurable (fun s : ℝ => Real.log (s+1/P)) μ :=
    (Real.measurable_log.comp (measurable_id.add_const _)).aestronglyMeasurable
  have hboundI : Integrable (fun s : ℝ => s + max (Real.log (1/s)) 0) μ :=
    hfirst.add hlog
  have hDCT : Tendsto (fun P : ℝ => ∫ s, Real.log (s+1/P) ∂μ) atTop
      (𝓝 (∫ s, Real.log s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hmeas)
      ((eventually_ge_atTop 1).mono hbound) hboundI ?_
    filter_upwards [hpos] with s hs
    have hl : Tendsto (fun P : ℝ => s+1/P) atTop (𝓝 s) := by
      simpa [one_div] using tendsto_inv_atTop_zero.const_add s
    exact (Real.continuousAt_log hs.ne').tendsto.comp hl
  apply hDCT.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
  have hP₀ : 0 < P := by linarith
  have hf : Integrable (fun s : ℝ => Real.log (s+1/P)) μ :=
    hboundI.mono' (hmeas P) (hbound P hP)
  have he : (fun s : ℝ => Real.log (1+s*P)) =ᵐ[μ]
      (fun s => Real.log (s+1/P) + Real.log P) := by
    filter_upwards [hpos] with s hs
    have hh : 1+s*P = (s+1/P)*P := by field_simp <;> ring
    rw [hh, Real.log_mul (by positivity) hP₀.ne']
  rw [integral_congr_ae he, integral_add hf (integrable_const _)]
  simp

/-- Usual stochastic dominance of the two squared-gain laws. -/
def FadingGainSurvivalOrder (μ₁ μ₂ : Measure ℂ) : Prop :=
  ∀ t ≥ 0, (μ₂.map (fun h => ‖h‖ ^ 2)) (Set.Ioi t) ≤
    (μ₁.map (fun h => ‖h‖ ^ 2)) (Set.Ioi t)

/-- Stochastic degradation between the actual coherent receiver laws. -/
def FadingDegraded (μ₁ μ₂ : Measure ℂ) : Prop :=
  ∃ K : ProbabilityTheory.Kernel CoherentOutput CoherentOutput,
    ProbabilityTheory.IsMarkovKernel K ∧
    ∀ x, K ∘ₘ fadingReceiverLaw μ₁ x = fadingReceiverLaw μ₂ x

/-- Less-noisy comparison on all auxiliary/input joint probability laws. -/
def FadingLessNoisy (μ₁ μ₂ : Measure ℂ) : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ],
    fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ

/-- Less-noisy comparison on all auxiliary/input joint probability laws of finite
average input power at most the given cap. -/
def FadingLessNoisyAtPower (μ₁ μ₂ : Measure ℂ) (P : ℝ) : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ],
    Integrable (fun x => ‖x‖ ^ 2) ρ.snd → (∫ x, ‖x‖ ^ 2 ∂ρ.snd) ≤ P →
      fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ

/-- Theorem 1(c) → (d). Even binary auxiliaries within one positive power cap
force usual stochastic dominance of the squared fading gains. -/
theorem survival_order_of_fading_binary_lessNoisy (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (P : ℝ) (hP : 0 < P)
    (hln : ∀ (ρ : Measure (Bool × ℂ)) [IsProbabilityMeasure ρ],
      Integrable (fun x => ‖x‖ ^ 2) ρ.snd → (∫ x, ‖x‖ ^ 2 ∂ρ.snd) ≤ P →
      fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ) :
    FadingGainSurvivalOrder μ₁ μ₂ := by
  have hm : Measurable (fun h : ℂ => ‖h‖ ^ 2) := by fun_prop
  let : IsProbabilityMeasure (μ₁.map (fun h => ‖h‖ ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ₂.map (fun h => ‖h‖ ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  intro t ht
  apply survival_order_of_nestedFlashRamps _ _ _ ht
  intro c hc b hb
  simpa only [nestedFlashRamp] using nestedFlash_ramp_order μ₁ μ₂ P hP hln c b hc hb

/-- The power-constrained less-noisy order at any fixed positive cap is
equivalent to stochastic dominance of the squared fading gains. -/
theorem fading_lessNoisyAtPower_iff_survival (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (P : ℝ) (hP : 0 < P) :
    FadingLessNoisyAtPower μ₁ μ₂ P ↔ FadingGainSurvivalOrder μ₁ μ₂ := by
  constructor
  · intro h
    apply survival_order_of_fading_binary_lessNoisy μ₁ μ₂ P hP
    intro ρ _ hI hpow
    exact h Bool ρ hI hpow
  · intro h U _ ρ _ _ _
    exact fading_lessNoisy_of_survival_order μ₁ μ₂ h ρ

/-- Theorem 1. The four orders in the manuscript coincide without any gain
moment condition. The preceding theorem also verifies the every-positive-cap version. -/
theorem fading_lessNoisy_collapse (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (FadingDegraded μ₁ μ₂ ↔ FadingLessNoisy μ₁ μ₂) ∧
    (FadingLessNoisy μ₁ μ₂ ↔ ∃ P > 0, FadingLessNoisyAtPower μ₁ μ₂ P) ∧
    ((∃ P > 0, FadingLessNoisyAtPower μ₁ μ₂ P) ↔ FadingGainSurvivalOrder μ₁ μ₂) := by
  have hDL : FadingDegraded μ₁ μ₂ → FadingLessNoisy μ₁ μ₂ := by
    intro h U _ ρ _
    exact fading_lessNoisy_of_degraded μ₁ μ₂ h ρ
  have hLP : FadingLessNoisy μ₁ μ₂ → ∃ P > 0, FadingLessNoisyAtPower μ₁ μ₂ P := by
    intro h
    exact ⟨1, zero_lt_one, fun U _ ρ _ _ _ => h U ρ⟩
  have hPS : (∃ P > 0, FadingLessNoisyAtPower μ₁ μ₂ P) → FadingGainSurvivalOrder μ₁ μ₂ := by
    rintro ⟨P, hP, h⟩
    exact (fading_lessNoisyAtPower_iff_survival μ₁ μ₂ P hP).mp h
  have hSD : FadingGainSurvivalOrder μ₁ μ₂ → FadingDegraded μ₁ μ₂ :=
    fading_degraded_of_survival_order μ₁ μ₂
  exact ⟨⟨hDL, hSD ∘ hPS ∘ hLP⟩, ⟨hLP, hDL ∘ hSD ∘ hPS⟩, ⟨hPS, hLP ∘ hDL ∘ hSD⟩⟩

/-- Increasing-concave order in the equivalent integrated-truncation form. -/
def FadingGainTruncationOrder (μ₁ μ₂ : Measure ℂ) : Prop :=
  ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
    ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2)

/-- More-capable comparison on all finite-power input laws. -/
def FadingMoreCapable (μ₁ μ₂ : Measure ℂ) : Prop :=
  ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν], Integrable (fun x => ‖x‖^2) ν →
    fadingAuxiliaryInformation μ₂ (ν.map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x,x)))

/-- More-capable comparison on all input laws at the prescribed positive power cap. -/
def FadingMoreCapableAtPower (μ₁ μ₂ : Measure ℂ) (P : ℝ) : Prop :=
  ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν], Integrable (fun x => ‖x‖^2) ν →
    (∫ x, ‖x‖^2 ∂ν) ≤ P →
    fadingAuxiliaryInformation μ₂ (ν.map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x,x)))

/-- The more-capable equivalence at every individual positive cap. -/
theorem fading_moreCapableAtPower_iff_truncationOrder
    (hImmse : GuoShamaiVerduVectorIMMSE2005) (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (P : ℝ) (hP : 0 < P) :
    FadingMoreCapableAtPower μ₁ μ₂ P ↔ FadingGainTruncationOrder μ₁ μ₂ := by
  constructor
  · intro h
    exact truncation_order_of_fading_moreCapable μ₁ μ₂ P hP h
  · intro h ν _ hν _
    exact fading_moreCapable_of_truncation_order hImmse μ₁ μ₂ hμ₁ hμ₂ h ν hν

/-- Theorem 2, with the vector I–MMSE theorem as an explicit cited premise. -/
theorem fading_moreCapable_characterization (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2))) :
    (FadingMoreCapable μ₁ μ₂ ↔ ∃ P > 0, FadingMoreCapableAtPower μ₁ μ₂ P) ∧
      ((∃ P > 0, FadingMoreCapableAtPower μ₁ μ₂ P) ↔ FadingGainTruncationOrder μ₁ μ₂) := by
  have hMP : FadingMoreCapable μ₁ μ₂ → ∃ P > 0, FadingMoreCapableAtPower μ₁ μ₂ P := by
    intro h
    exact ⟨1, zero_lt_one, fun ν _ hν _ => h ν hν⟩
  have hPT : (∃ P > 0, FadingMoreCapableAtPower μ₁ μ₂ P) → FadingGainTruncationOrder μ₁ μ₂ := by
    rintro ⟨P, hP, h⟩
    exact truncation_order_of_fading_moreCapable μ₁ μ₂ P hP h
  have hTM : FadingGainTruncationOrder μ₁ μ₂ → FadingMoreCapable μ₁ μ₂ := by
    intro h ν _ hν
    exact fading_moreCapable_of_truncation_order hImmse μ₁ μ₂ hμ₁ hμ₂ h ν hν
  exact ⟨⟨hMP, hTM ∘ hPT⟩, ⟨hPT, hMP ∘ hTM⟩⟩

/-- Theorem 3 needs only a finite first moment for receiver 1.
The gain order gives the second finite moment, the mean comparison, and
the more-capable comparison for every finite-power input law. -/
theorem fading_capacity_moreCapable_prerequisites (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2))) (horder : FadingGainTruncationOrder μ₁ μ₂) :
    Integrable id (μ₂.map (fun h => ‖h‖^2)) ∧
      (∫ s, s ∂μ₂.map (fun h => ‖h‖^2)) ≤ (∫ s, s ∂μ₁.map (fun h => ‖h‖^2)) ∧
      FadingMoreCapable μ₁ μ₂ := by
  let S (μ : Measure ℂ) := μ.map (fun h => ‖h‖^2)
  have hm : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂S μ, 0 ≤ s :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      (Eventually.of_forall fun _ => sq_nonneg _)
  obtain ⟨hμ₂, hmean⟩ := integrable_and_mean_of_truncation_order (S μ₁) (S μ₂)
    (hnn μ₁) (hnn μ₂) hμ₁ horder
  exact ⟨hμ₂, hmean, fun ν _ hν =>
    fading_moreCapable_of_truncation_order hImmse μ₁ μ₂ hμ₁ hμ₂ horder ν hν⟩

section NakagamiChannels
open ProbabilityTheory

variable {a₁ a₂ m₁ m₂ : ℝ} {μ₁ μ₂ : Measure ℂ}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
  (h₁ : μ₁.map (fun x => ‖x‖^2) = gammaMeasure a₁ (a₁/m₁))
  (h₂ : μ₂.map (fun x => ‖x‖^2) = gammaMeasure a₂ (a₂/m₂))

include ha₂ ha hm₁ hm₂ h₁ h₂

/-- Theorem 4(1)(i), for the coherent receivers with arbitrary phases. -/
theorem nakagami_channel_degradation :
    (FadingDegraded μ₁ μ₂ ↔ FadingLessNoisy μ₁ μ₂) ∧
    (FadingLessNoisy μ₁ μ₂ ↔ (a₁/a₂)*m₂ ≤ m₁) := by
  obtain ⟨hd,hl,hs⟩ := fading_lessNoisy_collapse μ₁ μ₂
  refine ⟨hd,(hl.trans hs).trans ?_⟩
  unfold FadingGainSurvivalOrder
  rw [h₁,h₂]
  exact nakagami_survival_iff ha₂ ha hm₁ hm₂

/-- Theorem 4(1)(iii). The two necessary conditions use flash probes alone. -/
theorem nakagami_channel_incomparable (hm : m₁ < m₂) :
    ¬ FadingMoreCapable μ₁ μ₂ ∧ ¬ FadingMoreCapable μ₂ μ₁ := by
  constructor
  · intro h
    have ht : FadingGainTruncationOrder μ₁ μ₂ :=
      truncation_order_of_fading_moreCapable μ₁ μ₂ 1 zero_lt_one
        (fun ν _ hν _ => h ν hν)
    unfold FadingGainTruncationOrder at ht
    rw [h₁,h₂] at ht
    exact hm.not_ge ((nakagami_truncation_iff ha₂ ha hm₁ hm₂).mp ht)
  · intro h
    obtain ⟨t,ht,hw⟩ := gamma_reverse_witness ha₂ ha
      (div_pos (ha₂.trans ha) hm₁) (div_pos ha₂ hm₂)
    have hh := truncation_order_of_fading_moreCapable μ₂ μ₁ 1 zero_lt_one
      (fun ν _ hν _ => h ν hν) t ht
    rw [h₁,h₂] at hh
    exact hw.not_ge hh

/-- The channel-order band of Theorem 4(1)(ii). Only the sufficient
more-capable direction invokes the cited I–MMSE identity. -/
theorem nakagami_channel_strict (hImmse : GuoShamaiVerduVectorIMMSE2005) :
    (FadingMoreCapable μ₁ μ₂ ∧ ¬ FadingDegraded μ₁ μ₂ ∧ ¬ FadingLessNoisy μ₁ μ₂) ↔
    m₂ ≤ m₁ ∧ m₁ < (a₁/a₂)*m₂ := by
  obtain ⟨hd,hl⟩ := nakagami_channel_degradation ha₂ ha hm₁ hm₂ h₁ h₂
  obtain ⟨hp,ht⟩ := fading_moreCapable_characterization hImmse μ₁ μ₂
    (by rw [h₁]; exact (nakagami_mean (ha₂.trans ha) hm₁).1)
    (by rw [h₂]; exact (nakagami_mean ha₂ hm₂).1)
  have hg : FadingGainTruncationOrder μ₁ μ₂ ↔ m₂ ≤ m₁ := by
    unfold FadingGainTruncationOrder
    rw [h₁,h₂]
    exact nakagami_truncation_iff ha₂ ha hm₁ hm₂
  rw [hp,ht,hg,hd,hl,not_le,and_self]

end NakagamiChannels

section RicianChannels

variable {K₁ K₂ m₁ m₂ : ℝ} {μ₁ μ₂ : Measure ℂ}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  (hk₂ : 0 ≤ K₂) (hk : K₂ < K₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
  (h₁ : μ₁.map (fun x => ‖x‖^2) = ricianMeasure K₁ ((K₁+1)/m₁))
  (h₂ : μ₂.map (fun x => ‖x‖^2) = ricianMeasure K₂ ((K₂+1)/m₂))

include hk₂ hk hm₁ hm₂ h₁ h₂

/-- Theorem 4(2)(i) for receivers with the stated Rician gain density. -/
theorem rician_channel_degradation :
    (FadingDegraded μ₁ μ₂ ↔ FadingLessNoisy μ₁ μ₂) ∧
    (FadingLessNoisy μ₁ μ₂ ↔ (K₁+1)/(K₂+1)*m₂ ≤ m₁) := by
  obtain ⟨hd,hl,hs⟩ := fading_lessNoisy_collapse μ₁ μ₂
  refine ⟨hd,(hl.trans hs).trans ?_⟩
  unfold FadingGainSurvivalOrder
  rw [h₁,h₂]
  exact rician_survival_iff hk₂ hk hm₁ hm₂

theorem rician_channel_incomparable (hm : m₁ < m₂) :
    ¬ FadingMoreCapable μ₁ μ₂ ∧
    ((K₁+1)/(K₂+1)*Real.exp (-(K₁-K₂))*m₂ < m₁ → ¬ FadingMoreCapable μ₂ μ₁) := by
  have hk₁ := hk₂.trans hk.le
  have hr₁ := div_pos (show 0 < K₁+1 by positivity) hm₁
  have hr₂ := div_pos (show 0 < K₂+1 by positivity) hm₂
  constructor
  · intro h
    have ht : FadingGainTruncationOrder μ₁ μ₂ :=
      truncation_order_of_fading_moreCapable μ₁ μ₂ 1 zero_lt_one
        (fun ν _ hν _ => h ν hν)
    unfold FadingGainTruncationOrder at ht
    rw [h₁,h₂] at ht
    have hp₁ := rician_probability hk₁ hr₁
    have hp₂ := rician_probability hk₂ hr₂
    obtain ⟨hi,he⟩ := rician_mean_parameter hk₁ hm₁
    obtain ⟨hj,hf⟩ := rician_mean_parameter hk₂ hm₂
    exact hm.not_ge (hf.ge.trans ((mean_order_of_truncation_order _ _ (rician_nonnegative _ _)
      (rician_nonnegative _ _) hi hj ht).trans he.le))
  · intro hband h
    have hz : (K₁+1)/m₁ * Real.exp (-K₁) < (K₂+1)/m₂ * Real.exp (-K₂) := by
      rw [neg_sub,Real.exp_sub] at hband
      rw [Real.exp_neg,Real.exp_neg]
      field_simp at hband ⊢
      linarith
    obtain ⟨t,ht,hw⟩ := rician_deficit hk₁ hk₂ hr₁ hr₂ hz
    have hh := truncation_order_of_fading_moreCapable μ₂ μ₁ 1 zero_lt_one
      (fun ν _ hν _ => h ν hν) t ht
    rw [h₁,h₂] at hh
    exact hw.not_ge hh

theorem rician_below_threshold (hband : m₁ < (K₁+1)/(K₂+1)*m₂) :
    ¬ FadingDegraded μ₁ μ₂ ∧ ¬ FadingLessNoisy μ₁ μ₂ ∧
    (¬ ∀ u > 0, (∫ x, reverseProbe u x ∂μ₂.map (fun x => ‖x‖^2)) ≤
      ∫ x, reverseProbe u x ∂μ₁.map (fun x => ‖x‖^2)) ∧
    Integrable (fun s : ℝ => max (Real.log (1/s)) 0) (μ₂.map (fun x => ‖x‖^2)) := by
  have hk₁ := hk₂.trans hk.le
  have hr₂ := div_pos (show 0 < K₂+1 by positivity) hm₂
  have hr : (K₂+1)/m₂ < (K₁+1)/m₁ := by
    rw [div_lt_div_iff₀ hm₂ hm₁,mul_comm (K₂+1)]
    rwa [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < K₂+1)] at hband
  obtain ⟨t,ht,hw⟩ := rician_survival_failure hk₁ hk₂ hr₂ hr
  obtain ⟨hd,hl,hs⟩ := fading_lessNoisy_collapse μ₁ μ₂
  have hn : ¬ FadingLessNoisy μ₁ μ₂ := by
    intro h
    have hh := (hl.trans hs).mp h t ht
    rw [h₁,h₂] at hh
    exact hw.not_ge hh
  refine ⟨mt hd.mp hn,hn,?_⟩
  rw [h₁,h₂]
  obtain ⟨u,hu,hlt⟩ := ((eventually_gt_atTop 0).and
    (rician_reverse_laplace hk₁ hk₂ hr₂ hr)).exists
  exact ⟨fun h => hlt.not_ge (h u hu),rician_log_moment hk₂ hr₂⟩


/-- The Rician strict band in Theorem 4(2)(ii), using the stated density.
The only external input is the vector I–MMSE identity in Theorem 2. -/
theorem rician_channel_strict (hImmse : GuoShamaiVerduVectorIMMSE2005) :
    (FadingMoreCapable μ₁ μ₂ ∧ ¬ FadingDegraded μ₁ μ₂ ∧ ¬ FadingLessNoisy μ₁ μ₂) ↔
    m₂ ≤ m₁ ∧ m₁ < (K₁+1)/(K₂+1)*m₂ := by
  obtain ⟨hd,hl⟩ := rician_channel_degradation hk₂ hk hm₁ hm₂ h₁ h₂
  obtain ⟨hp,ht⟩ := fading_moreCapable_characterization hImmse μ₁ μ₂
    (by rw [h₁]; exact (rician_mean_parameter (hk₂.trans hk.le) hm₁).1)
    (by rw [h₂]; exact (rician_mean_parameter hk₂ hm₂).1)
  have hg : FadingGainTruncationOrder μ₁ μ₂ ↔ m₂ ≤ m₁ := by
    unfold FadingGainTruncationOrder
    rw [h₁,h₂]
    exact rician_truncation_iff hk₂ hk.le hm₁ hm₂
  rw [hp,ht,hg,hd,hl,not_le,and_self]

end RicianChannels

run_cmd do
  for result in #[``rician_channel_strict, ``rician_channel_degradation, ``rician_channel_incomparable, ``rician_below_threshold,
      ``nakagami_channel_degradation, ``nakagami_channel_incomparable,
      ``nakagami_channel_strict, ``survival_order_of_nestedFlashRamps, ``highSnrCapacityOffset, ``nakagami_survival_iff, ``gammaGainMean,
      ``integral_min_eq_integral_survival, ``integral_min_tendsto_mean, ``mean_order_of_truncation_order,
      ``gainQuantile, ``ordered_gain_quantile_coupling, ``ordered_gain_conditional_kernel,
      ``ordered_complex_gain_kernel, ``circularNoise, ``degradeObservation,
      ``gaussian_garbling_fixed_gains, ``fadingReceiverLaw, ``fading_degraded_of_survival_order,
      ``fadingReceiverKernel_apply, ``jointInformation_parallelComp_le,
      ``fading_lessNoisy_of_degraded, ``fading_lessNoisy_of_survival_order,
      ``halfNormal_abs_mean, ``flash_logMixture_clipped, ``flash_rareLogRatio_clipped,
      ``flashGaussian_rareLogRatio, ``halfNormal_shiftLikelihood_mean,
      ``flashGaussian_commonLogRatio, ``flashGaussianLogIntegrals_bound,
      ``binaryGaussian_row_kl, ``binaryGaussian_row_kl_ne_top,
      ``flashBinary_jointInformation, ``binaryGaussian_jointInformation,
      ``binaryGaussian_jointInformation_ne_top, ``flashGaussian_realInformation_eq,
      ``flashGaussianLogIntegrals_uniform, ``circularNoise_map_parts,
      ``binaryCircularKernel_map_parts, ``flashGaussian_circularInformation_eq_real,
      ``flashCircularJoint_fst, ``flashCircularJoint_eq_map,
      ``flashCircularInformation_ne_top, ``flashCircularInformation_bound,
      ``normalizedFlash_tendsto, ``integral_normalizedFlash_tendsto,
      ``flashCircularJoint_input_power, ``flashInputPower_tendsto,
      ``circularNoise_map_unit, ``flash_klDiv_map_equiv, ``flashCircularInformation_eq_real,
      ``fixedGainJointKernel_apply, ``fadingAuxiliaryInformation_eq_lintegral,
      ``flashInputJoint_probability, ``fixedGain_flash_jointInformation,
      ``fadingFlash_normalized_eq_integral, ``truncation_order_of_fading_moreCapable,
      ``nestedFlash_binary_chain, ``nestedFlashInputJoint_snd, ``nestedFlashInputJoint_power,
      ``fadingNestedFlash_chain, ``fadingNestedFlash_normalized_eq_difference,
      ``nestedFlash_truncationDifference_order, ``nestedFlash_ramp_order,
      ``survival_order_of_fading_binary_lessNoisy, ``fading_lessNoisyAtPower_iff_survival,
      ``fading_lessNoisy_collapse, ``integral_le_of_gainTruncationOrder,
      ``fixedGainJointInformation_eq_modulus, ``complexGainJoint_map_realVector,
      ``complexGainInformation_eq_realVector, ``realVectorPower_map_parts,
      ``integrable_realVectorPower_map_parts, ``fadingInputInformation_eq_lintegral,
      ``GuoShamaiVerduVectorIMMSE2005, ``complexGainMMSE_antitone,
      ``complexGainMMSE_eq_realVector, ``complexGainInformation_hasDerivWithinAt,
      ``realVectorGainMMSE_le_optimalLinearRisk, ``complexGainMMSE_le_optimalLinearRisk,
      ``complexGainInformation_regular_of_IMMSE, ``fadingInputInformation_eq_integral_of_IMMSE,
      ``fading_moreCapable_of_truncation_order, ``fading_moreCapableAtPower_iff_truncationOrder,
      ``fading_moreCapable_characterization, ``integrable_and_mean_of_truncation_order,
      ``fading_capacity_moreCapable_prerequisites, ``continuous_uniformMessage_fano_full,
      ``FadingBroadcastCode.jointLaw_error_eq, ``FadingBroadcastCode.rate_fano,
      ``fading_relativeInformation_chain, ``fading_information_chain, ``fading_conditionalInformation_le,
      ``fadingTruncate_tail_le, ``fadingMeshRound_norm_bounds, ``fadingMeshRound_distance_lt,
      ``fadingMeshRound_truncate_law, ``jointInformation_map_snd_equiv,
      ``jointInformation_output_chain, ``jointInformation_replace_output_toReal,
      ``fadingHybridBlockLaw_split, ``fadingHybridSplitJoint_shared,
      ``fadingHybrid_information_telescope, ``fadingHybrid_information_finite,
      ``coherent_coordinate_conditional_information, ``fadingHybrid_conditional_information_le,
      ``fadingHybrid_block_moreCapable,
      ``fadingBroadcastBlockLaw_rectangle, ``FadingBroadcastCode.enforcePower_word_bound,
      ``FadingBroadcastCode.enforcePower_averageError_le, ``fading_strict_rate_split,
      ``fadingWordEnergy_iid_outage_tendsto, ``exists_fading_power_constrained_code,
      ``truncation_chord, ``crossing_line, ``residual_integral, ``density_crossing_order, ``density_deficit_at_zero,
      ``gamma_density_measurable, ``gamma_density_finite, ``gamma_density_real, ``gamma_ratio_convex,
      ``gamma_truncation_of_mean_le, ``gamma_reverse_witness, ``gamma_nonnegative, ``nakagami_mean, ``nakagami_truncation_iff,
      ``reverseProbe_nonneg, ``reverseProbe_integrable, ``reverseProbe_lower, ``reverseProbe_upper,
      ``reverseProbe_separation, ``gamma_reverse_laplace, ``log_inv_rpow_le, ``gamma_log_moment, ``nakagami_reverse_band,
      ``bessel_majorant, ``bessel_summable, ``bessel_continuous, ``bessel_one_le, ``bessel_exp_bound,
      ``continuous_ricianDensity, ``measurable_ricianPDF, ``finite_ricianPDF, ``ricianDensity_lower,
      ``ricianPDF_real, ``ricianDensity_upper, ``ricianDensity_zero, ``ricianPDF_mixture, ``rician_integral_mixture,
      ``poisson_weights, ``poisson_first_moment, ``rician_probability, ``rician_nonnegative, ``rician_mean,
      ``rician_mean_parameter, ``rician_deficit, ``rician_tail_pos, ``rician_tail_ratio,
      ``rician_reverse_laplace, ``rician_survival_failure, ``rician_log_moment,
      ``rician_poisson_mixture, ``rician_survival_of_rate_le, ``rician_survival_iff,
      ``shift_zero, ``shift_nonneg, ``shift_majorant, ``shift_summable, ``shift_term_deriv,
      ``shift_deriv, ``shift_continuous, ``shift_recurrence, ``shift_differentiable,
      ``scaled_shift_deriv, ``ricG_deriv, ``ricG₁_deriv, ``rician_parameter_deriv,
      ``rician_primitive, ``rician_shortfall_deriv, ``rician_shortfall_antitone,
      ``rician_truncation_identity, ``survival_truncation_mono, ``rician_truncation_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
