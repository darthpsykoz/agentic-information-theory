import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.InputMMSE
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConcaveGainOrder

/-! Arbitrary-input Gaussian information regularity and the more-capable order. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The real-valued mutual information of the physical complex observation, in nats. -/
noncomputable def complexGainInformationReal (ν : Measure ℂ) (s : ℝ) : ℝ :=
  (complexGainInformation ν s).toReal

/-- The exact analytic conclusions of Lemma 1. -/
structure ComplexGainInformationRegularity (ν : Measure ℂ) : Prop where
  zero : complexGainInformationReal ν 0 = 0
  monotone : MonotoneOn (complexGainInformationReal ν) (Ici 0)
  continuous : ContinuousOn (complexGainInformationReal ν) (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) (complexGainInformationReal ν)
  lipschitz : ∀ x ≥ 0, ∀ y ≥ 0,
    |complexGainInformationReal ν y - complexGainInformationReal ν x| ≤
      (∫ x, ‖x‖^2 ∂ν) * |y-x|
  bounds : ∀ s ≥ 0, 0 ≤ complexGainInformationReal ν s ∧
    complexGainInformationReal ν s ≤ Real.log (1+s*(∫ x, ‖x‖^2 ∂ν)) ∧
    Real.log (1+s*(∫ x, ‖x‖^2 ∂ν)) ≤ s*(∫ x, ‖x‖^2 ∂ν)

/-- Lemma 1, with the real-vector I–MMSE identity supplied explicitly. The
normalized derivative, estimator comparisons, and logarithmic bound are proved here. -/
theorem complexGainInformation_regular_of_IMMSE (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖^2) ν) :
    ComplexGainInformationRegularity ν := by
  let f := complexGainInformationReal ν
  let d := fun s => (complexGainMMSE ν s).toReal
  let P := ∫ x, ‖x‖^2 ∂ν
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hd (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt f (d s) (Ici 0) s :=
    (complexGainInformation_hasDerivWithinAt hImmse ν hν hs).2
  have hD : DifferentiableOn ℝ f (Ici 0) := fun s hs => (hd s hs).differentiableWithinAt
  have hC := hD.continuousOn
  have hDint : DifferentiableOn ℝ f (interior (Ici 0)) := hD.mono interior_subset
  have hd_nonneg (s : ℝ) : 0 ≤ d s := ENNReal.toReal_nonneg
  have hderiv (s : ℝ) (hs : s ∈ interior (Ici 0)) : deriv f s = d s := by
    have hm := mem_interior_iff_mem_nhds.mp hs
    exact ((hd s (interior_subset hs)).hasDerivAt hm).deriv
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hC hDint (fun s hs => by
    rw [hderiv s hs]
    exact hd_nonneg s)
  have hanti : AntitoneOn (deriv f) (interior (Ici 0)) := by
    intro x hx y hy hxy
    rw [hderiv x hx, hderiv y hy]
    have he := complexGainMMSE_antitone ν (interior_subset hx) (interior_subset hy) hxy
    have hyfin : complexGainMMSE ν y ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [complexGainMMSE_eq_realVector ν (interior_subset hy)]
      exact realVectorGainMMSE_le_linearRisk _
        (integrable_realVectorPower_map_parts ν hν) _ 0
    have hxfin : complexGainMMSE ν x ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [complexGainMMSE_eq_realVector ν (interior_subset hx)]
      exact realVectorGainMMSE_le_linearRisk _
        (integrable_realVectorPower_map_parts ν hν) _ 0
    exact (ENNReal.toReal_le_toReal hyfin hxfin).mpr he
  have hconc := hanti.concaveOn_of_deriv (convex_Ici 0) hC hDint
  have hlogDeriv (s : ℝ) (hs : s ∈ Ici 0) :
      HasDerivAt (fun t => Real.log (1+t*P)) (P / (1+s*P)) s := by
    have ht : 0 < 1 + s * P := by
      have hs' : 0 ≤ s := hs
      positivity
    have hlin : HasDerivAt (fun t : ℝ => 1+t*P) P s := by
      have hlin₀ := (hasDerivAt_const s (1:ℝ)).add ((hasDerivAt_id s).mul_const P)
      change HasDerivAt (fun t : ℝ => 1+t*P) (0+1*P) s at hlin₀
      simpa only [zero_add, one_mul] using hlin₀
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log ht.ne').comp s hlin
  have hlogBound (s : ℝ) (hs : 0 ≤ s) : d s ≤ P / (1+s*P) :=
    complexGainMMSE_le_optimalLinearRisk ν hν hs
  have hDle (s : ℝ) (hs : s ∈ Ici 0) : ‖d s‖ ≤ P := by
    have hs' : 0 ≤ s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg _)]
    refine (hlogBound s hs').trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hP (le_add_of_nonneg_right (mul_nonneg hs' hP))
  have hzero : f 0 = 0 := by
    dsimp [f, complexGainInformationReal]
    rw [complexGainInformation_zero, ENNReal.toReal_zero]
  have hlogMono : MonotoneOn ((fun s => Real.log (1+s*P)) - f) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => P/(1+s*P)-d s) (convex_Ici 0)
    · have hlogC : ContinuousOn (fun s => Real.log (1+s*P)) (Ici 0) :=
        fun s hs => (hlogDeriv s hs).continuousAt.continuousWithinAt
      exact hlogC.sub hC
    · intro s hs
      exact ((hlogDeriv s (interior_subset hs)).hasDerivWithinAt.sub
        (hd s (interior_subset hs))).mono interior_subset
    · exact fun s hs => sub_nonneg.mpr (hlogBound s (interior_subset hs))
  refine ⟨hzero, hmono, hC, hconc, ?_, ?_⟩
  · intro x hx y hy
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hDle hx hy
  · intro s hs
    have hb := hlogMono (a := 0) (b := s) (mem_Ici.mpr le_rfl) hs hs
    simp only [Pi.sub_apply, zero_mul, add_zero, Real.log_one, hzero, sub_zero] at hb
    refine ⟨ENNReal.toReal_nonneg, sub_nonneg.mp hb, ?_⟩
    have ht : 0 < 1+s*P := by positivity
    linarith [Real.log_le_sub_one_of_pos ht]

private theorem complexGainInformation_nonpos (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : s ≤ 0) : complexGainInformation ν s = 0 := by
  rw [← complexGainInformation_zero ν]
  simp [complexGainInformation, complexGainJoint, Real.sqrt_eq_zero_of_nonpos hs]

private theorem complexGainInformation_measurable_of_IMMSE (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖^2) ν) :
    Measurable (complexGainInformation ν) := by
  let f := complexGainInformationReal ν
  have H := complexGainInformation_regular_of_IMMSE hImmse ν hν
  have he : f = f ∘ fun s => max 0 s := by
    funext s
    by_cases hs : 0 ≤ s
    · simp [max_eq_right hs]
    · simp [max_eq_left (le_of_not_ge hs), f, complexGainInformationReal,
        complexGainInformation_nonpos ν (le_of_not_ge hs), complexGainInformation_zero]
  have hc : Continuous f := by
    rw [he, ← continuousOn_univ]
    exact H.continuous.comp ((continuous_const.max continuous_id).continuousOn)
      (fun s _ => le_max_left 0 s)
  have hR : complexGainInformation ν = fun s => ENNReal.ofReal (f s) := by
    funext s
    symm
    apply ENNReal.ofReal_toReal
    by_cases hs : 0 ≤ s
    · exact (complexGainInformation_hasDerivWithinAt hImmse ν hν hs).1
    · simp [complexGainInformation_nonpos ν (le_of_not_ge hs)]
  rw [hR]
  exact ENNReal.measurable_ofReal.comp hc.measurable

private theorem gainLaw_nonneg (μ : Measure ℂ) :
    ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
  (ae_map_iff ((by fun_prop : Measurable (fun h : ℂ => ‖h‖^2)).aemeasurable)
    measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)

/-- Actual coherent mutual information is the real gain expectation under
the finite input and gain second-moment hypotheses. -/
theorem fadingInputInformation_eq_integral_of_IMMSE (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id (μ.map (fun h => ‖h‖^2))) (hν : Integrable (fun x => ‖x‖^2) ν) :
    fadingAuxiliaryInformation μ (ν.map (fun x => (x,x))) =
      ENNReal.ofReal (∫ s, complexGainInformationReal ν s ∂μ.map (fun h => ‖h‖^2)) := by
  let M := μ.map (fun h => ‖h‖^2)
  let f := complexGainInformationReal ν
  let P := ∫ x, ‖x‖^2 ∂ν
  have hm := complexGainInformation_measurable_of_IMMSE hImmse ν hν
  have H := complexGainInformation_regular_of_IMMSE hImmse ν hν
  have hi : Integrable f M := by
    refine (hμ.const_mul P).mono' (ENNReal.measurable_toReal.comp hm).aestronglyMeasurable ?_
    filter_upwards [gainLaw_nonneg μ] with s hs
    obtain ⟨h₀,h₁,h₂⟩ := H.bounds s hs
    change ‖f s‖ ≤ P*s
    rw [Real.norm_eq_abs, abs_of_nonneg h₀, mul_comm]
    exact h₁.trans h₂
  rw [fadingInputInformation_eq_lintegral μ ν hm, ofReal_integral_eq_lintegral_ofReal hi]
  · refine lintegral_congr_ae ((gainLaw_nonneg μ).mono fun s hs => ?_)
    exact (ENNReal.ofReal_toReal (complexGainInformation_hasDerivWithinAt hImmse ν hν hs).1).symm
  · exact .of_forall fun _ => ENNReal.toReal_nonneg

/-- Theorem 2(c) → (a) for the actual coherent receiver. The truncation-order
criterion is used directly and the vector I–MMSE identity is explicit. -/
theorem fading_moreCapable_of_truncation_order (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖^2) ν) :
    fadingAuxiliaryInformation μ₂ (ν.map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x,x))) := by
  let M₁ := μ₁.map (fun h => ‖h‖^2)
  let M₂ := μ₂.map (fun h => ‖h‖^2)
  have hm : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  let : IsProbabilityMeasure M₁ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure M₂ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have H := complexGainInformation_regular_of_IMMSE hImmse ν hν
  rw [fadingInputInformation_eq_integral_of_IMMSE hImmse μ₁ ν hμ₁ hν,
    fadingInputInformation_eq_integral_of_IMMSE hImmse μ₂ ν hμ₂ hν]
  apply ENNReal.ofReal_le_ofReal
  have hP : 0 ≤ ∫ x : ℂ, ‖x‖^2 ∂ν := integral_nonneg (fun x => sq_nonneg ‖x‖)
  refine integral_le_of_gainTruncationOrder M₁ M₂ (gainLaw_nonneg μ₁) (gainLaw_nonneg μ₂)
    hμ₁ hμ₂ horder H.zero H.monotone H.concave hP ?_
  intro x y hx hxy
  refine (le_abs_self _).trans ?_
  simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using H.lipschitz x hx y (hx.trans hxy)

end InfoTheory.PaperProofs.FadingBcStochasticOrders
