import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.RowDeletion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Interior optimization of the symmetric-noise deletion exponent. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

open Set Filter
open scoped Topology ContDiff

/-- Unnormalized positive-likelihood mass under the symmetric tilt. -/
noncomputable def upMass (p s : ℝ) : ℝ :=
  (1-p) * Real.exp (-s * logLikelihoodStep p)

/-- Unnormalized negative-likelihood mass under the symmetric tilt. -/
noncomputable def downMass (p s : ℝ) : ℝ :=
  p * Real.exp (s * logLikelihoodStep p)

/-- Normalizer for the tilted law with empty-pool probability `q`. -/
noncomputable def tiltNormalizer (p q s : ℝ) : ℝ :=
  1 - q * tiltGain p s

theorem normalizer_eq (p q s : ℝ) :
    tiltNormalizer p q s = (1-q) + q * (upMass p s + downMass p s) := by
  unfold tiltNormalizer tiltGain upMass downMass
  ring

private theorem upMass_pos {p s : ℝ} (hp : p < 1) : 0 < upMass p s :=
  mul_pos (sub_pos.mpr hp) (Real.exp_pos _)

private theorem downMass_pos {p s : ℝ} (hp : 0 < p) : 0 < downMass p s :=
  mul_pos hp (Real.exp_pos _)

private theorem tiltNormalizer_pos {p q s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 < q) (hq₁ : q < 1) : 0 < tiltNormalizer p q s := by
  rw [normalizer_eq]
  exact add_pos (sub_pos.mpr hq₁) (mul_pos hq (add_pos (upMass_pos hp₁) (downMass_pos hp)))

private theorem logLikelihoodStep_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1/2) :
    0 < logLikelihoodStep p :=
  Real.log_pos ((one_lt_div hp).mpr (by linarith))

private theorem upMass_hasDerivAt (p s : ℝ) :
    HasDerivAt (upMass p) (-logLikelihoodStep p * upMass p s) s := by
  convert (((hasDerivAt_id s).neg.mul_const (logLikelihoodStep p)).exp.const_mul (1-p))
    using 1 <;> first | rfl | (simp [upMass] <;> ring)

private theorem downMass_hasDerivAt (p s : ℝ) :
    HasDerivAt (downMass p) (logLikelihoodStep p * downMass p s) s := by
  convert (((hasDerivAt_id s).mul_const (logLikelihoodStep p)).exp.const_mul p)
    using 1 <;> first | rfl | (simp [downMass] <;> ring)

private theorem tiltNormalizer_hasDerivAt (p q s : ℝ) :
    HasDerivAt (tiltNormalizer p q)
      (-(q * logLikelihoodStep p * (upMass p s - downMass p s))) s := by
  convert ((hasDerivAt_const s (1-q)).add
      (((upMass_hasDerivAt p s).add (downMass_hasDerivAt p s)).const_mul q)) using 1
  · funext t
    exact normalizer_eq _ _ _
  · ring

/-- The derivative of the deletion log moment with respect to its tilt. -/
noncomputable def logMomentSlope (p q s : ℝ) : ℝ :=
  q * logLikelihoodStep p * (upMass p s - downMass p s) / tiltNormalizer p q s

theorem logMoment_hasDerivAt {p q s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (fun t => logMoment p t q) (logMomentSlope p q s) s := by
  have hZ := tiltNormalizer_pos (s := s) hp hp₁ hq hq₁
  convert ((tiltNormalizer_hasDerivAt p q s).log hZ.ne').neg using 1
  · rfl
  · simp [logMomentSlope, neg_div]

private noncomputable def logMomentCurvature (p q s : ℝ) : ℝ :=
  -(q * (logLikelihoodStep p)^2 *
    ((1-q) * (upMass p s + downMass p s) + 4*q*upMass p s*downMass p s)) /
      (tiltNormalizer p q s)^2

private theorem logMomentSlope_hasDerivAt {p q s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (logMomentSlope p q) (logMomentCurvature p q s) s := by
  have hZ := tiltNormalizer_pos (s := s) hp hp₁ hq hq₁
  convert ((((upMass_hasDerivAt p s).sub (downMass_hasDerivAt p s)).const_mul
    (q * logLikelihoodStep p)).div (tiltNormalizer_hasDerivAt p q s) hZ.ne') using 1
  · rfl
  · unfold logMomentCurvature
    field_simp [hZ.ne']
    rw [normalizer_eq]
    simp only [Pi.sub_apply]
    ring

private theorem logMomentCurvature_neg {p q s : ℝ} (hp : 0 < p) (hp₁ : p < 1/2)
    (hq : 0 < q) (hq₁ : q < 1) : logMomentCurvature p q s < 0 := by
  have hP : p < 1 := by linarith
  have hu := upMass_pos (s := s) hP
  have hd := downMass_pos (s := s) hp
  have hStep := logLikelihoodStep_pos hp hp₁
  have hZ := tiltNormalizer_pos (s := s) hp hP hq hq₁
  unfold logMomentCurvature
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (pow_pos hZ 2)

/-- Numerator of the derivative of the logarithmic moment divided by the
tilted sparsity weight. -/
noncomputable def tiltStationarity (θ p q s : ℝ) : ℝ :=
  (θ+s*(1-θ))*logMomentSlope p q s - (1-θ)*logMoment p s q

private theorem tiltStationarity_hasDerivAt {θ p q s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hq : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (tiltStationarity θ p q) ((θ+s*(1-θ)) * logMomentCurvature p q s) s := by
  have hden := (hasDerivAt_const s θ).add ((hasDerivAt_id s).mul_const (1-θ))
  convert ((hden.mul (logMomentSlope_hasDerivAt hp hp₁ hq hq₁)).sub
    ((logMoment_hasDerivAt hp hp₁ hq hq₁).const_mul (1-θ))) using 1
  · rfl
  · simp only [Pi.add_apply, id_eq, one_mul, zero_add]
    ring

private theorem normalizedLogMoment_hasDerivAt {θ p q s : ℝ} (hden : θ+s*(1-θ) ≠ 0)
    (hp : 0 < p) (hp₁ : p < 1) (hq : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (normalizedLogMoment θ p q) (tiltStationarity θ p q s / (θ+s*(1-θ))^2) s := by
  have hb := (hasDerivAt_const s θ).add ((hasDerivAt_id s).mul_const (1-θ))
  convert ((logMoment_hasDerivAt hp hp₁ hq hq₁).div hb hden) using 1
  · rfl
  · simp only [tiltStationarity, Pi.add_apply, id_eq, one_mul, zero_add]
    congr 1
    ring

private theorem tiltStationarity_zero_pos {θ p q : ℝ} (hθ : 0 < θ)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : 0 < q) :
    0 < tiltStationarity θ p q 0 := by
  have hZ : tiltNormalizer p q 0 = 1 := by
    rw [normalizer_eq]
    simp [upMass, downMass]
  have hg : logMoment p 0 q = 0 := by
    change -Real.log (tiltNormalizer p q 0) = 0
    simp [hZ]
  unfold tiltStationarity logMomentSlope
  rw [hg, hZ]
  simp [upMass, downMass]
  have hStep := logLikelihoodStep_pos hp hp₁
  have hdiff : 0 < 1-p-p := by linarith
  positivity

private theorem halfMass_eq {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    upMass p (1/2) = downMass p (1/2) := by
  have hp' := sub_pos.mpr hp₁
  have hStep : Real.exp (logLikelihoodStep p) = (1-p)/p :=
    Real.exp_log (div_pos hp' hp)
  unfold upMass downMass
  calc
    _ = p * (Real.exp (logLikelihoodStep p) * Real.exp (-(1/2) * logLikelihoodStep p)) := by
      rw [hStep]
      field_simp [hp.ne']
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

private theorem tiltStationarity_half_neg {θ p q : ℝ} (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : 0 < q) (hq₁ : q < 1) :
    tiltStationarity θ p q (1/2) < 0 := by
  have hP : p < 1 := by linarith
  have heq := halfMass_eq hp hP
  have hu := upMass_pos (s := 1/2) hP
  have hprod : upMass p (1/2) * downMass p (1/2) = (1-p) * p := by
    unfold upMass downMass
    rw [mul_mul_mul_comm, ← Real.exp_add]
    rw [show -(1/2 : ℝ) * logLikelihoodStep p + (1/2)*logLikelihoodStep p = 0 by ring]
    simp
  have hmass : upMass p (1/2) + downMass p (1/2) < 1 := by
    rw [← heq] at hprod ⊢
    have hh : (upMass p (1/2))^2 < (1/2 : ℝ)^2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hp₁.ne)]
    linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 1/2) hh]
  have hZ : tiltNormalizer p q (1/2) < 1 := by
    rw [normalizer_eq]
    nlinarith [mul_pos hq (sub_pos.mpr hmass)]
  have hg : 0 < logMoment p (1/2) q :=
    neg_pos.mpr (Real.log_neg (tiltNormalizer_pos hp hP hq hq₁) hZ)
  unfold tiltStationarity logMomentSlope
  rw [heq, sub_self, mul_zero, zero_div, mul_zero, zero_sub]
  exact neg_neg_of_pos (mul_pos (sub_pos.mpr hθ₁) hg)

private theorem tiltStationarity_strictAnti {θ p q : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : 0 < q) (hq₁ : q < 1) :
    StrictAntiOn (tiltStationarity θ p q) (Icc 0 (1/2)) := by
  have hP : p < 1 := by linarith
  have hder (s : ℝ) := tiltStationarity_hasDerivAt (θ := θ) (s := s) hp hP hq hq₁
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s _ => (hder s).continuousAt.continuousWithinAt)
  intro s hs
  rw [interior_Icc] at hs
  have hs₀ := hs.1
  rw [(hder s).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (logMomentCurvature_neg hp hp₁ hq hq₁)

/-- At a fixed empty-pool probability, the stationary tilt strictly
increases with the sparsity exponent. -/
theorem tiltStationarity_roots_strictMono {θ₁ θ₂ p q s₁ s₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (hθ : θ₁ < θ₂)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Ioo (0 : ℝ) (1/2)) (hs₂ : s₂ ∈ Ioo (0 : ℝ) (1/2))
    (hr₁ : tiltStationarity θ₁ p q s₁ = 0) (hr₂ : tiltStationarity θ₂ p q s₂ = 0) :
    s₁ < s₂ := by
  have hp' : p < 1 := by linarith [hp.2]
  have hStep := logLikelihoodStep_pos hp.1 hp.2
  have hdown : downMass p s₁ < downMass p (1/2) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs₁.2 hStep)) hp.1
  have hup : upMass p (1/2) ≤ upMass p s₁ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs₁.2.le) hStep.le)) (sub_nonneg.mpr hp'.le)
  have hdu : downMass p s₁ < upMass p s₁ :=
    hdown.trans_le ((halfMass_eq hp.1 hp').symm.le.trans hup)
  have hz : 0 < logMomentSlope p q s₁ :=
    div_pos (mul_pos (mul_pos hq.1 hStep) (sub_pos.mpr hdu))
      (tiltNormalizer_pos hp.1 hp' hq.1 hq.2)
  have hb : 0 < θ₁+s₁*(1-θ₁) := add_pos_of_pos_of_nonneg h₁.1
    (mul_nonneg hs₁.1.le (sub_nonneg.mpr h₁.2.le))
  have hg : 0 < logMoment p s₁ q := by
    have hEq : (θ₁+s₁*(1-θ₁))*logMomentSlope p q s₁ =
        (1-θ₁)*logMoment p s₁ q := sub_eq_zero.mp hr₁
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr h₁.2.le)
    rw [← hEq]
    exact mul_pos hb hz
  have he : tiltStationarity θ₂ p q s₁ = tiltStationarity θ₁ p q s₁ +
      (θ₂-θ₁)*((1-s₁)*logMomentSlope p q s₁+logMoment p s₁ q) := by
    unfold tiltStationarity
    ring
  have hpos : 0 < tiltStationarity θ₂ p q s₁ := by
    rw [he,hr₁,zero_add]
    exact mul_pos (sub_pos.mpr hθ)
      (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs₁.2]) hz.le) hg)
  have ha := tiltStationarity_strictAnti h₂.1 h₂.2 hp.1 hp.2 hq.1 hq.2
  by_contra! h
  have hle := ha.antitoneOn ⟨hs₂.1.le,hs₂.2.le⟩ ⟨hs₁.1.le,hs₁.2.le⟩ h
  rw [hr₂] at hle
  exact (not_le_of_gt hpos) hle

/-- The normalized objective has a unique strictly interior maximizer for every
nondegenerate empty-pool probability. The stationarity equation holds there. -/
theorem normalizedLogMoment_unique_maximizer {θ p q : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : 0 < q) (hq₁ : q < 1) :
    ∃ s ∈ Ioo 0 (1/2), tiltStationarity θ p q s = 0 ∧
      ∀ t ∈ Icc 0 (1/2), t ≠ s → normalizedLogMoment θ p q t < normalizedLogMoment θ p q s := by
  have hp' : p < 1 := by linarith
  have hder (s : ℝ) := tiltStationarity_hasDerivAt (θ := θ) (s := s) hp hp' hq hq₁
  have hc : ContinuousOn (tiltStationarity θ p q) (Icc 0 (1/2 : ℝ)) :=
    fun s _ => (hder s).continuousAt.continuousWithinAt
  have hzero := tiltStationarity_zero_pos hθ hp hp₁ hq
  have hhalf := tiltStationarity_half_neg hθ₁ hp hp₁ hq hq₁
  obtain ⟨s, hs, hψ⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/2) hc
    (show 0 ∈ Icc (tiltStationarity θ p q (1/2)) (tiltStationarity θ p q 0) from
      ⟨hhalf.le, hzero.le⟩)
  have hs' : s ∈ Ioo 0 (1/2) := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · intro he
      exact hzero.ne' (he ▸ hψ)
    · intro he
      exact hhalf.ne (he ▸ hψ)
  refine ⟨s,hs',hψ,?_⟩
  have hanti := tiltStationarity_strictAnti hθ hθ₁ hp hp₁ hq hq₁
  have hden (t : ℝ) (ht : 0 ≤ t) : 0 < θ+t*(1-θ) :=
    hθ.trans_le (le_add_of_nonneg_right (mul_nonneg ht (by linarith)))
  have hJ (t : ℝ) (ht : 0 ≤ t) :=
    normalizedLogMoment_hasDerivAt (hden t ht).ne' hp hp' hq hq₁
  intro t ht htne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · have hmono : StrictMonoOn (normalizedLogMoment θ p q) (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu =>
        (hJ u hu.1).continuousAt.continuousWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      rw [(hJ u hu.1.le).deriv]
      have hpu := hanti ⟨hu.1.le, hu.2.le.trans hs.2⟩ hs hu.2
      rw [hψ] at hpu
      exact div_pos hpu (pow_pos (hden u hu.1.le) 2)
    exact hmono ⟨ht.1,hlt.le⟩ ⟨hs.1,le_rfl⟩ hlt
  · have hanti' : StrictAntiOn (normalizedLogMoment θ p q) (Icc s (1/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu =>
        (hJ u (hs.1.trans hu.1)).continuousAt.continuousWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      have hu₀ := hs.1.trans hu.1.le
      rw [(hJ u hu₀).deriv]
      have hnu := hanti hs ⟨hu₀,hu.2.le⟩ hu.1
      rw [hψ] at hnu
      exact div_neg_of_neg_of_pos hnu (pow_pos (hden u hu₀) 2)
    exact hanti' ⟨le_rfl,hs.2⟩ ⟨hgt.le,ht.2⟩ hgt

private noncomputable def optimalTilt {θ p : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (q : ℝ) : ℝ :=
  if hq : q ∈ Ioo 0 1 then
    (normalizedLogMoment_unique_maximizer hθ hθ₁ hp hp₁ hq.1 hq.2).choose
  else 0

private theorem optimalTilt_spec {θ p q : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : q ∈ Ioo 0 1) :
    let s := optimalTilt hθ hθ₁ hp hp₁ q
    s ∈ Ioo 0 (1/2) ∧ tiltStationarity θ p q s = 0 ∧
      ∀ t ∈ Icc 0 (1/2), t ≠ s → normalizedLogMoment θ p q t < normalizedLogMoment θ p q s := by
  dsimp only
  rw [optimalTilt, dif_pos hq]
  exact (normalizedLogMoment_unique_maximizer hθ hθ₁ hp hp₁ hq.1 hq.2).choose_spec

private theorem optimalTilt_contDiffAt {θ p q : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hq : q ∈ Ioo 0 1) :
    ContDiffAt ℝ 1 (optimalTilt hθ hθ₁ hp hp₁) q := by
  have hp' : p < 1 := by linarith
  let s := optimalTilt hθ hθ₁ hp hp₁ q
  have ⟨hs,hroot,_⟩ := optimalTilt_spec hθ hθ₁ hp hp₁ hq
  change s ∈ Ioo 0 (1/2) at hs
  change tiltStationarity θ p q s = 0 at hroot
  let f := fun z : ℝ × ℝ => tiltStationarity θ p z.1 z.2
  have hZ := (tiltNormalizer_pos (s := s) hp hp' hq.1 hq.2).ne'
  have hf : ContDiffAt ℝ 1 f (q,s) := by
    unfold f tiltStationarity logMomentSlope logMoment tiltNormalizer tiltGain upMass downMass
    fun_prop (disch := exact hZ)
  let d := (θ+s*(1-θ)) * logMomentCurvature p q s
  have hd : d ≠ 0 := (mul_neg_of_pos_of_neg
    (by have h := hs.1; positivity) (logMomentCurvature_neg hp hp₁ hq.1 hq.2)).ne
  have hder : HasDerivAt (fun t => f (q,t)) d s :=
    tiltStationarity_hasDerivAt hp hp' hq.1 hq.2
  have heq : fderiv ℝ f (q,s) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight d := by
    have h := hf.differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
    rw [← (h.hasFDerivAt.comp s (hasFDerivAt_prodMk_right q s)).fderiv]
    exact hder.hasFDerivAt.fderiv
  have hinv : (fderiv ℝ f (q,s) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [heq]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := (1 : ℝ →L[ℝ] ℝ).smulRight d⁻¹)
    all_goals
      ext z
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hd]
  let g := hf.implicitFunction (by norm_num) hinv
  have hg : ContDiffAt ℝ 1 g q := hf.contDiffAt_implicitFunction (by norm_num) hinv
  have hgs : g q = s := hf.implicitFunction_apply_self (by norm_num) hinv
  have hclose : ∀ᶠ r in 𝓝 q, g r ∈ Ioo 0 (1/2) := hg.continuousAt.eventually
    (by rw [hgs]; exact Ioo_mem_nhds hs.1 hs.2)
  have hzero : ∀ᶠ r in 𝓝 q, f (r, g r) = f (q,s) :=
    hf.eventually_apply_implicitFunction (by norm_num) hinv
  apply hg.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2, hclose, hzero] with r hr hgr hzr
  have ⟨ho, hoz, _⟩ := optimalTilt_spec hθ hθ₁ hp hp₁ hr
  have hh := (tiltStationarity_strictAnti hθ hθ₁ hp hp₁ hr.1 hr.2).injOn
    ⟨ho.1.le,ho.2.le⟩ ⟨hgr.1.le,hgr.2.le⟩
  apply hh
  exact hoz.trans (hzr.trans hroot).symm

/-- The manuscript's tilt maximizer is continuously differentiable in positive
normalized pool size, with the exact first-order equation and strict uniqueness. -/
theorem rowDeletion_unique_smooth_tilt {θ p : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) :
    ∃ S : ℝ → ℝ, ContDiffOn ℝ 1 S (Ioi 0) ∧
      ∀ x > 0, let q := Real.exp (-x)
        S x ∈ Ioo 0 (1/2) ∧ tiltStationarity θ p q (S x) = 0 ∧
        rowDeletion θ p x = x * normalizedLogMoment θ p q (S x) ∧
        ∀ t ∈ Icc 0 (1/2), t ≠ S x →
          x * normalizedLogMoment θ p q t < x * normalizedLogMoment θ p q (S x) := by
  let q (x : ℝ) := Real.exp (-x)
  let S (x : ℝ) := optimalTilt hθ hθ₁ hp hp₁ (q x)
  have hq (x : ℝ) (hx : 0 < x) : q x ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  refine ⟨S, ?_, ?_⟩
  · intro x hx
    have h := (optimalTilt_contDiffAt hθ hθ₁ hp hp₁ (hq x hx)).comp x
      (show ContDiffAt ℝ 1 q x by unfold q; fun_prop)
    exact h.contDiffWithinAt
  · intro x hx
    have ⟨hs,hstation,hmax⟩ := optimalTilt_spec hθ hθ₁ hp hp₁ (hq x hx)
    have hlo (t : ℝ) (ht : t ∈ Icc 0 (1/2)) (ht' : t ≠ S x) :
        x * normalizedLogMoment θ p (q x) t < x * normalizedLogMoment θ p (q x) (S x) :=
      mul_lt_mul_of_pos_left (hmax t ht ht') hx
    refine ⟨hs,hstation, ?_, hlo⟩
    unfold rowDeletion
    refine IsGreatest.csSup_eq ⟨⟨S x, ⟨hs.1.le,hs.2.le⟩, ?_⟩, ?_⟩
    · exact mul_div_assoc _ _ _
    · rintro _ ⟨t,ht,rfl⟩
      change x * logMoment p t (q x) / (θ + t*(1-θ)) ≤ _
      rw [mul_div_assoc]
      change x * normalizedLogMoment θ p (q x) t ≤ _
      by_cases he : t = S x
      · rw [he]
      · exact (hlo t ht he).le

open Lean in
run_cmd do
  for decl in #[``tiltStationarity_roots_strictMono, ``normalizedLogMoment_unique_maximizer,
      ``rowDeletion_unique_smooth_tilt] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
