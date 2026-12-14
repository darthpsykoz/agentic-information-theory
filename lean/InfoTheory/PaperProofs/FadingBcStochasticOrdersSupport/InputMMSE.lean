import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ArbitraryGaussianInput
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-! Squared-error estimation on the actual Gaussian observation laws. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem realVectorPower_measurable : Measurable realVectorPower := by
  unfold realVectorPower
  fun_prop

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private noncomputable def bayesRisk {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] (J : Measure (A × Y)) (loss : A → A → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ g : {g : Y → A // Measurable g}, ∫⁻ p, loss p.1 (g.val p.2) ∂J

/-- The MMSE over all measurable estimators for the unit-noise real-vector channel. -/
noncomputable def realVectorGainMMSE (ν : Measure (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
  bayesRisk (realVectorGainJoint ν t) (fun x y => ENNReal.ofReal (realVectorPower (x-y)))

/-- The MMSE over all measurable estimators for the circular-noise complex channel. -/
noncomputable def complexGainMMSE (ν : Measure ℂ) (s : ℝ) : ℝ≥0∞ :=
  bayesRisk (complexGainJoint ν s) (fun x y => ENNReal.ofReal (‖x-y‖ ^ 2))

/-- Guo, Shamai, and Verdú, IEEE Trans. Inf. Theory 51(4), 1261–1282,
2005, Theorem 2, equation (22), with the identity matrix in dimension two
(DOI 10.1109/TIT.2005.844072). The derivative at zero is the right derivative.
The likelihood uses two independent standard normal coordinates. -/
def GuoShamaiVerduVectorIMMSE2005 : Prop :=
  ∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν], Integrable realVectorPower ν →
    ∀ t ≥ 0, jointInformation (realVectorGainJoint ν t) ≠ ∞ ∧
      HasDerivWithinAt (fun r => (jointInformation (realVectorGainJoint ν r)).toReal)
        ((realVectorGainMMSE ν t).toReal / 2) (Ici 0) t

set_option maxHeartbeats 1000000 in
private theorem complexGainJoint_garbling (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((complexGainJoint ν t).prod circularNoise).map
      (fun p => (p.1.1, degradeObservation (Real.sqrt t : ℂ) p.1.2 (Real.sqrt s : ℂ) p.2)) =
        complexGainJoint ν s := by
  let a : ℂ := Real.sqrt t
  let b : ℂ := Real.sqrt s
  let D := fun y z => degradeObservation a y b z
  have hD : Measurable (fun p : ℂ × ℂ => D p.1 p.2) := by
    unfold D degradeObservation
    split_ifs <;> fun_prop
  let F := fun p : ℂ × ℂ => (p.1, a * p.1 + p.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  let G := fun p : (ℂ × ℂ) × ℂ => (p.1.1, D p.1.2 p.2)
  have hG : Measurable G := measurable_fst.comp measurable_fst |>.prodMk
    (hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have han : ‖a‖ ^ 2 = t := by
    simp [a, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt (hs.trans hst)]
  have hbn : ‖b‖ ^ 2 = s := by
    simp [b, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt hs]
  have h : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by rwa [han, hbn]
  have hp := Measure.map_prod_map (ν.prod circularNoise) circularNoise hF
    (measurable_id : Measurable (id : ℂ → ℂ))
  rw [Measure.map_id] at hp
  change (((ν.prod circularNoise).map F).prod circularNoise).map G = _
  rw [hp, Measure.map_map hG (hF.prodMap measurable_id)]
  ext S hS
  rw [Measure.map_apply (hG.comp (hF.prodMap measurable_id)) hS,
    complexGainJoint, Measure.map_apply (by fun_prop) hS]
  rw [Measure.prod_apply ((hG.comp (hF.prodMap measurable_id)) hS),
    Measure.prod_apply ((by fun_prop : Measurable (fun p : ℂ × ℂ => (p.1, b*p.1+p.2))) hS)]
  rw [lintegral_prod _ (by
    exact (measurable_measure_prodMk_left ((hG.comp (hF.prodMap measurable_id)) hS)).aemeasurable)]
  apply lintegral_congr
  intro x
  have hz : Measurable (fun z : ℂ × ℂ => (a*x + z.1, z.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun z : ℂ × ℂ => D (a*x + z.1) z.2) := hD.comp hz
  have hh : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  have he := congrArg (fun M : Measure ℂ => M (Prod.mk x ⁻¹' S))
    (gaussian_garbling_fixed_gains (x := x) h)
  have hm' : Measurable (fun z : ℂ => b*x+z) := measurable_const.add measurable_id
  rw [Measure.map_apply hm hh, Measure.map_apply hm' hh, Measure.prod_apply (hm hh)] at he
  exact he

set_option maxHeartbeats 1000000 in
/-- Additional gain cannot worsen the minimal mean-square error. -/
theorem complexGainMMSE_antitone (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    AntitoneOn (complexGainMMSE ν) (Ici 0) := by
  intro s hs t ht hst
  change complexGainMMSE ν t ≤
    ⨅ g : {g : ℂ → ℂ // Measurable g}, ∫⁻ p, ENNReal.ofReal (‖p.1-g.val p.2‖^2) ∂complexGainJoint ν s
  apply le_iInf
  intro g
  let D y z := degradeObservation (Real.sqrt t : ℂ) y (Real.sqrt s : ℂ) z
  have hD : Measurable (fun p : ℂ × ℂ => D p.1 p.2) := by
    unfold D degradeObservation
    split_ifs <;> fun_prop
  let T (p : (ℂ × ℂ) × ℂ) := (p.1.1, D p.1.2 p.2)
  have hT₂ : Measurable (fun p : (ℂ × ℂ) × ℂ => D p.1.2 p.2) :=
    hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk hT₂
  let L (p : ℂ × ℂ) := ENNReal.ofReal (‖p.1-g.val p.2‖^2)
  have hL : Measurable L := by
    have hgs : Measurable (fun p : ℂ × ℂ => g.val p.2) := g.property.comp measurable_snd
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.sub hgs).norm.pow_const 2)
  let G := L ∘ T
  have hG : Measurable G := hL.comp hT
  change complexGainMMSE ν t ≤ ∫⁻ p, L p ∂complexGainJoint ν s
  rw [← complexGainJoint_garbling ν hs hst, lintegral_map hL hT]
  change complexGainMMSE ν t ≤ ∫⁻ p, G p ∂(complexGainJoint ν t).prod circularNoise
  have hJ : IsFiniteMeasure (complexGainJoint ν t) := by unfold complexGainJoint; infer_instance
  rw [lintegral_prod_symm' _ hG]
  calc
    complexGainMMSE ν t = ∫⁻ _ : ℂ, complexGainMMSE ν t ∂circularNoise := by simp
    _ ≤ ∫⁻ z, ∫⁻ p, G (p,z) ∂complexGainJoint ν t ∂circularNoise := by
      refine lintegral_mono fun z => ?_
      let f y := g.val (D y z)
      have hf : Measurable f :=
        g.property.comp (hD.comp (measurable_id.prodMk measurable_const))
      exact iInf_le (fun k : {k : ℂ → ℂ // Measurable k} =>
        ∫⁻ p, ENNReal.ofReal (‖p.1 - k.val p.2‖ ^ 2) ∂complexGainJoint ν t) ⟨f,hf⟩

private theorem complexPower_sub_eq_realVector (x y : ℂ) :
    realVectorPower (Complex.measurableEquivRealProd x - Complex.measurableEquivRealProd y) =
      ‖x-y‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [realVectorPower, pow_two, Complex.sub_re, Complex.sub_im]

set_option maxHeartbeats 1000000 in
/-- Real/imaginary recoding and output rescaling preserve the exact Bayes risk. -/
theorem complexGainMMSE_eq_realVector (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    complexGainMMSE ν s =
      realVectorGainMMSE (ν.map Complex.measurableEquivRealProd) (2*s) := by
  let E := Complex.measurableEquivRealProd
  let F := scaledRealParts
  let J := complexGainJoint ν s
  rw [complexGainMMSE, realVectorGainMMSE, ← complexGainJoint_map_realVector ν hs]
  change bayesRisk J (fun x y => ENNReal.ofReal (‖x-y‖ ^ 2)) =
    bayesRisk (J.map (E.prodCongr F)) (fun x y => ENNReal.ofReal (realVectorPower (x-y)))
  apply le_antisymm
  · unfold bayesRisk
    apply le_iInf
    intro g
    let g' := (E.symm : ℝ × ℝ → ℂ) ∘ g.val ∘ F
    have hg' : Measurable g' := E.symm.measurable.comp (g.property.comp F.measurable)
    refine (iInf_le _ ⟨g',hg'⟩).trans_eq ?_
    have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (realVectorPower (p.1 - g.val p.2))) := by
      have hgs : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g.val p.2) :=
        g.property.comp measurable_snd
      exact ENNReal.measurable_ofReal.comp (realVectorPower_measurable.comp (measurable_fst.sub hgs))
    rw [lintegral_map hm (E.prodCongr F).measurable]
    exact lintegral_congr fun p => by
      change ENNReal.ofReal (‖p.1 - E.symm (g.val (F p.2))‖ ^ 2) =
        ENNReal.ofReal (realVectorPower (E p.1 - g.val (F p.2)))
      rw [← complexPower_sub_eq_realVector, E.apply_symm_apply]
  · unfold bayesRisk
    apply le_iInf
    intro g
    let g' := (E : ℂ → ℝ × ℝ) ∘ g.val ∘ F.symm
    have hg' : Measurable g' := E.measurable.comp (g.property.comp F.symm.measurable)
    refine (iInf_le _ ⟨g',hg'⟩).trans_eq ?_
    have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (realVectorPower (p.1 - g' p.2))) := by
      have hgs : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g' p.2) :=
        hg'.comp measurable_snd
      exact ENNReal.measurable_ofReal.comp (realVectorPower_measurable.comp (measurable_fst.sub hgs))
    change (∫⁻ p, ENNReal.ofReal (realVectorPower (p.1-g' p.2)) ∂J.map (E.prodCongr F)) = _
    rw [lintegral_map hm (E.prodCongr F).measurable]
    exact lintegral_congr fun p => by
      change ENNReal.ofReal (realVectorPower (E p.1 - E (g.val (F.symm (F p.2))))) =
        ENNReal.ofReal (‖p.1-g.val p.2‖ ^ 2)
      rw [F.symm_apply_apply, complexPower_sub_eq_realVector]

/-- The exact complex I–MMSE conversion. Doubling the squared gain cancels
the real-vector factor of one half in the derivative. -/
theorem complexGainInformation_hasDerivWithinAt (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖^2) ν)
    {s : ℝ} (hs : 0 ≤ s) :
    complexGainInformation ν s ≠ ∞ ∧
      HasDerivWithinAt (fun t => (complexGainInformation ν t).toReal)
        (complexGainMMSE ν s).toReal (Ici 0) s := by
  let E := Complex.measurableEquivRealProd
  let : IsProbabilityMeasure (ν.map E) :=
    (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hfin, hderiv⟩ := hImmse (ν.map E) (integrable_realVectorPower_map_parts ν hν)
    (2*s) (by positivity)
  refine ⟨by rwa [complexGainInformation_eq_realVector ν hs], ?_⟩
  have hmul : HasDerivWithinAt (fun t : ℝ => 2*t) 2 (Ici 0) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).hasDerivWithinAt
  have hmap : MapsTo (fun t : ℝ => 2*t) (Ici 0) (Ici 0) :=
    fun t ht => mem_Ici.mpr (mul_nonneg (by norm_num) ht)
  have h := hderiv.comp s hmul hmap
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← complexGainMMSE_eq_realVector ν hs] at h
  apply h.congr
  · intro t ht
    rw [Function.comp_apply, complexGainInformation_eq_realVector ν ht]
  · rw [Function.comp_apply, complexGainInformation_eq_realVector ν hs]

private theorem standardNormal_affineSquare (a k : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((a-k*z)^2) ∂gaussianReal 0 1) = ENNReal.ofReal (a^2+k^2) := by
  let γ := gaussianReal 0 1
  have hZ : Integrable (fun z : ℝ => z) γ := IsGaussian.integrable_id
  have hZ2 : Integrable (fun z : ℝ => z^2) γ :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal 2)
  have hmean : (∫ z : ℝ, z ∂γ) = 0 := integral_id_gaussianReal
  have hsq : (∫ z : ℝ, z^2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    have hm : AEMeasurable (fun z : ℝ => z) (gaussianReal 0 1) := measurable_id.aemeasurable
    rw [variance_eq_integral hm, integral_id_gaussianReal] at h
    simpa [γ] using h
  have hp : (fun z : ℝ => (a-k*z)^2) =
      (fun z : ℝ => a^2 + ((-2*a*k)*z + k^2*z^2)) := by
    funext z; ring
  have hI : Integrable (fun z : ℝ => (a-k*z)^2) γ := by
    rw [hp]
    exact (integrable_const _).add ((hZ.const_mul _).add (hZ2.const_mul _))
  change (∫⁻ z, ENNReal.ofReal ((a-k*z)^2) ∂γ) = _
  have h₁ : Integrable (fun z : ℝ => (-2*a*k)*z) γ := hZ.const_mul _
  have h₂ : Integrable (fun z : ℝ => k^2*z^2) γ := hZ2.const_mul _
  have h₁₂ : Integrable (fun z : ℝ => (-2*a*k)*z + k^2*z^2) γ := h₁.add h₂
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => sq_nonneg _), hp,
    integral_add (integrable_const _) h₁₂, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, hmean, hsq]
  simp

private theorem standardNormal_pair_affineSquare (a b k : ℝ) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((a-k*z.1)^2 + (b-k*z.2)^2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (a^2+b^2+2*k^2) := by
  rw [lintegral_prod _ (by fun_prop)]
  have hinner (z : ℝ) :
      (∫⁻ y, ENNReal.ofReal ((a-k*z)^2 + (b-k*y)^2) ∂gaussianReal 0 1) =
        ENNReal.ofReal ((a-k*z)^2) + ENNReal.ofReal (b^2+k^2) := by
    simp_rw [ENNReal.ofReal_add (sq_nonneg (a-k*z)) (sq_nonneg _)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      standardNormal_affineSquare]
  simp_rw [hinner]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    standardNormal_affineSquare, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The exact risk upper bound of the linear vector estimator with gain `k`. -/
theorem realVectorGainMMSE_le_linearRisk (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : Integrable realVectorPower ν) (t k : ℝ) :
    realVectorGainMMSE ν t ≤
      ENNReal.ofReal ((1-k*Real.sqrt t)^2 * (∫ x, realVectorPower x ∂ν) + 2*k^2) := by
  let g : (ℝ × ℝ) → ℝ × ℝ := fun y => (k*y.1,k*y.2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  refine (iInf_le (fun g : {g : (ℝ × ℝ) → ℝ × ℝ // Measurable g} =>
    ∫⁻ p, ENNReal.ofReal (realVectorPower (p.1-g.val p.2)) ∂realVectorGainJoint ν t) ⟨g,hg⟩).trans_eq ?_
  change (∫⁻ p, ENNReal.ofReal (realVectorPower (p.1-g p.2)) ∂realVectorGainJoint ν t) = _
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (realVectorPower (p.1-g p.2))) := by
    have hgs : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g p.2) := hg.comp measurable_snd
    exact ENNReal.measurable_ofReal.comp (realVectorPower_measurable.comp (measurable_fst.sub hgs))
  rw [realVectorGainJoint, lintegral_map hm (by fun_prop), lintegral_prod _ (by
    exact (hm.comp (by fun_prop)).aemeasurable)]
  let d := 1-k*Real.sqrt t
  have he (x z : ℝ × ℝ) :
      realVectorPower (x-g (Real.sqrt t*x.1+z.1,Real.sqrt t*x.2+z.2)) =
        (d*x.1-k*z.1)^2 + (d*x.2-k*z.2)^2 := by
    simp [realVectorPower, g, d]
    ring
  simp_rw [he, standardNormal_pair_affineSquare]
  have hterm (x : ℝ × ℝ) :
      (d*x.1)^2 + (d*x.2)^2 + 2*k^2 = d^2 * realVectorPower x + 2*k^2 := by
    unfold realVectorPower
    ring
  simp_rw [hterm]
  have hdν : Integrable (fun x => d^2 * realVectorPower x) ν := hν.const_mul _
  have hI : Integrable (fun x => d^2 * realVectorPower x + 2*k^2) ν :=
    hdν.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (.of_forall fun x => by unfold realVectorPower; positivity),
    integral_add hdν (integrable_const _), integral_const_mul]
  simp [d]

/-- Optimization of the linear estimator bounds the vector MMSE by the
Gaussian-input risk at the same total power. -/
theorem realVectorGainMMSE_le_optimalLinearRisk (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : Integrable realVectorPower ν) {t : ℝ} (ht : 0 ≤ t) :
    (realVectorGainMMSE ν t).toReal ≤
      (∫ x, realVectorPower x ∂ν) / (1 + t * (∫ x, realVectorPower x ∂ν) / 2) := by
  let P := ∫ x, realVectorPower x ∂ν
  have hP : 0 ≤ P := integral_nonneg (fun x => by unfold realVectorPower; positivity)
  let k := Real.sqrt t * P / (2+t*P)
  have hden : 0 < 2+t*P := by positivity
  have h := realVectorGainMMSE_le_linearRisk ν hν t k
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    ENNReal.ofReal_ne_top).mpr h
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans_eq ?_
  change (1-k*Real.sqrt t)^2 * P + 2*k^2 = P / (1+t*P/2)
  have hks : k * Real.sqrt t = t*P/(2+t*P) := by
    dsimp [k]
    rw [div_mul_eq_mul_div]
    congr 1
    rw [show Real.sqrt t * P * Real.sqrt t = (Real.sqrt t)^2 * P by ring,
      Real.sq_sqrt ht]
  have hk2 : k^2 = t*P^2/(2+t*P)^2 := by
    dsimp [k]
    rw [div_pow, mul_pow, Real.sq_sqrt ht]
  rw [hks,hk2]
  have hden' : 0 < 1+t*P/2 := by positivity
  field_simp [hden.ne', hden'.ne']
  <;> ring

/-- For circular complex noise the linear-estimator bound has denominator
one plus SNR times the complex input power. -/
theorem complexGainMMSE_le_optimalLinearRisk (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => ‖x‖^2) ν) {s : ℝ} (hs : 0 ≤ s) :
    (complexGainMMSE ν s).toReal ≤
      (∫ x, ‖x‖^2 ∂ν) / (1 + s * (∫ x, ‖x‖^2 ∂ν)) := by
  let E := Complex.measurableEquivRealProd
  let : IsProbabilityMeasure (ν.map E) :=
    (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  have hh := realVectorGainMMSE_le_optimalLinearRisk (ν.map E)
    (integrable_realVectorPower_map_parts ν hν) (by positivity : 0 ≤ 2*s)
  rw [← complexGainMMSE_eq_realVector ν hs, realVectorPower_map_parts] at hh
  convert hh using 1 <;> ring

end InfoTheory.PaperProofs.FadingBcStochasticOrders
