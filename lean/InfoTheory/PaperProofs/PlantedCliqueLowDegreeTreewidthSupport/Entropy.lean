import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Critical edge density for the low-degree planted-clique crossover. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Real Set

noncomputable def entropyScore (p : ℝ) : ℝ := binEntropy p / sqrt p
noncomputable def criticalEquation (p : ℝ) : ℝ := -p * log p + (1+p) * log (1-p)
noncomputable def binaryRenyiTwo (p : ℝ) : ℝ := -log (p^2 + (1-p)^2)
noncomputable def degreeConstant (p : ℝ) : ℝ := 2*p / binEntropy p ^ 2
noncomputable def stepRatio (p : ℝ) : ℝ := (1-p)/p
noncomputable def centerShift (p : ℝ) : ℝ :=
  log (2 / (exp 1 * binEntropy p)) + binEntropy p / 4
noncomputable def logarithmicShift (p : ℝ) : ℝ := degreeConstant p * (2 + 3/2 * binEntropy p)

private theorem equation_continuousOn : ContinuousOn criticalEquation (Ico 0 1) := by
  intro p hp
  have hl : ContinuousAt (fun x : ℝ => log (1-x)) p :=
    (Real.continuousAt_log (sub_ne_zero.mpr (ne_of_gt hp.2))).comp
      (continuousAt_const.sub continuousAt_id)
  have hr : ContinuousAt (fun x : ℝ => (1+x) * log (1-x)) p :=
    (continuousAt_const.add continuousAt_id).mul hl
  have h : ContinuousAt (fun x : ℝ => -(x * log x) + (1+x)*log (1-x)) p :=
    Real.continuous_mul_log.continuousAt.neg.add hr
  have he : criticalEquation = (fun x : ℝ => -(x * log x) + (1+x)*log (1-x)) := by
    funext x
    rw [criticalEquation, neg_mul]
  rw [he]
  exact h.continuousWithinAt

private theorem equation_deriv {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt criticalEquation (log (1-p) - log p - 2/(1-p)) p := by
  have h1 : 1-p ≠ 0 := by linarith [hp.2]
  have hlog := (hasDerivAt_id p).log hp.1.ne'
  have hs := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).log h1
  have h : HasDerivAt criticalEquation
      (-1 * log p + -p * (1/p) + ((0+1)*log (1-p) + (1+p)*((0-1)/(1-p)))) p :=
    ((hasDerivAt_id p).neg.mul hlog).add
      (((hasDerivAt_const p (1:ℝ)).add (hasDerivAt_id p)).mul hs)
  convert h using 1
  field_simp [hp.1.ne', h1]
  ring

theorem equation_strictConcave : StrictConcaveOn ℝ (Ico 0 1) criticalEquation := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ico 0 1) equation_continuousOn
  intro p hp
  rw [interior_Ico] at hp
  have hset : Ioo (0:ℝ) 1 ∈ nhds p := Ioo_mem_nhds hp.1 hp.2
  have he : deriv criticalEquation =ᶠ[nhds p] (fun x => log (1-x) - log x - 2/(1-x)) :=
    Filter.mem_of_superset hset fun x hx => (equation_deriv hx).deriv
  change deriv (deriv criticalEquation) p < 0
  rw [he.deriv_eq]
  have hs : 1-p ≠ 0 := by linarith [hp.2]
  have hd := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
  have h : HasDerivAt (fun x => log (1-x) - log x - 2/(1-x))
      ((0-1)/(1-p) - 1/p - (0*(1-p) - 2*(0-1))/(1-p)^2) p :=
    ((hd.log hs).sub ((hasDerivAt_id p).log hp.1.ne')).sub
      ((hasDerivAt_const p (2:ℝ)).div hd hs)
  have hformula : deriv (fun x => log (1-x) - log x - 2/(1-x)) p =
      -1/(p*(1-p)) - 2/(1-p)^2 := by
    rw [h.deriv]
    field_simp [hs, hp.1.ne']
    ring
  rw [hformula]
  have hpos : 0 < 1-p := by linarith [hp.2]
  have h₁ := div_pos (show (0:ℝ) < 1 by norm_num) (mul_pos hp.1 hpos)
  have h₂ : 0 < 2/(1-p)^2 := by positivity
  rw [neg_div]
  linarith

private theorem log_one_fifth : log (1/5 : ℝ) = -log 5 := by
  rw [log_div (by norm_num) (by norm_num), log_one, zero_sub]

private theorem log_one_fourth : log (1/4 : ℝ) = -log 4 := by
  rw [log_div (by norm_num) (by norm_num), log_one, zero_sub]

theorem equation_endpoint_signs : 0 < criticalEquation (1/5) ∧ criticalEquation (1/4) < 0 := by
  have hl₁ := Real.log_lt_log (by positivity : 0 < (5:ℝ)^5)
    (by norm_num : (5:ℝ)^5 < (4:ℝ)^6)
  have hl₂ := Real.log_lt_log (by positivity : 0 < (3:ℝ)^5)
    (by norm_num : (3:ℝ)^5 < (4:ℝ)^4)
  simp only [Real.log_pow, Nat.cast_ofNat] at hl₁ hl₂
  have ha : 1-(1/5:ℝ) = 4/5 := by norm_num
  have hb : 1-(1/4:ℝ) = 3/4 := by norm_num
  unfold criticalEquation
  rw [ha, hb, log_one_fifth, log_one_fourth, log_div (by norm_num : (4:ℝ) ≠ 0),
    log_div (by norm_num : (3:ℝ) ≠ 0)] <;> norm_num <;> constructor <;> linarith

private theorem equation_sign_before {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : criticalEquation p = 0) (hx₀ : 0 < x) (hxp : x < p) :
    0 < criticalEquation x := by
  have ht : 0 < x/p := div_pos hx₀ hp.1
  have ht' : x/p < 1 := (div_lt_one hp.1).2 hxp
  have hfirst : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have hsecond : p ∈ Ico (0:ℝ) 1 := ⟨hp.1.le,hp.2⟩
  have htcompl : 0 < 1-x/p := by linarith
  have h := equation_strictConcave.2 hfirst hsecond hp.1.ne htcompl ht (by ring)
  have hzero : criticalEquation 0 = 0 := by simp [criticalEquation]
  simpa [smul_eq_mul, hz, hzero, div_mul_cancel₀ x hp.1.ne'] using h

private theorem equation_sign_after {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : criticalEquation p = 0) (hpx : p < x) (hx₁ : x < 1) :
    criticalEquation x < 0 := by
  have hx₀ : 0 < x := hp.1.trans hpx
  have ht : 0 < p/x := div_pos hp.1 hx₀
  have ht' : p/x < 1 := (div_lt_one hx₀).2 hpx
  have hfirst : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have hsecond : x ∈ Ico (0:ℝ) 1 := ⟨hx₀.le,hx₁⟩
  have htcompl : 0 < 1-p/x := by linarith
  have h := equation_strictConcave.2 hfirst hsecond hx₀.ne htcompl ht (by ring)
  have hzero : criticalEquation 0 = 0 := by simp [criticalEquation]
  have hmul : (p/x) * criticalEquation x < 0 := by
    simpa [smul_eq_mul, hz, hzero, div_mul_cancel₀ p hx₀.ne'] using h
  by_contra! hnonneg
  exact (not_lt_of_ge (mul_nonneg ht.le hnonneg)) hmul

private theorem score_deriv {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt entropyScore (criticalEquation p / (2*p*sqrt p)) p := by
  have hs := sqrt_pos.2 hp.1
  have h := (hasDerivAt_binEntropy hp.1.ne' hp.2.ne).div (hasDerivAt_sqrt hp.1.ne') hs.ne'
  change HasDerivAt entropyScore _ p at h
  convert h using 1
  simp only [criticalEquation, binEntropy, log_inv]
  field_simp [hp.1.ne', hs.ne']
  rw [sq_sqrt hp.1.le]
  ring

theorem criticalDensity : ∃ p ∈ Ioo (1/5:ℝ) (1/4), criticalEquation p = 0 ∧
    (∀ x ∈ Ioo (0:ℝ) 1, criticalEquation x = 0 → x = p) ∧
    ∀ x ∈ Ioc (0:ℝ) 1, x ≠ p → entropyScore x < entropyScore p := by
  have hab : (1/5:ℝ) ≤ 1/4 := by norm_num
  have hcont : ContinuousOn criticalEquation (Icc (1/5:ℝ) (1/4)) :=
    equation_continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨p, hp, hpzero⟩ := (intermediate_value_Icc' hab hcont)
    (show 0 ∈ Icc (criticalEquation (1/4)) (criticalEquation (1/5)) from
      ⟨equation_endpoint_signs.2.le,equation_endpoint_signs.1.le⟩)
  have hp₀ : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hscore : ContinuousOn entropyScore (Ioi (0:ℝ)) := by
    intro x hx
    exact (binEntropy_continuous.continuousAt.div continuous_sqrt.continuousAt
      (sqrt_pos.2 hx).ne').continuousWithinAt
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_⟩, hpzero, ?_, ?_⟩
  · intro h; rw [← h] at hpzero; exact equation_endpoint_signs.1.ne' hpzero
  · intro h; rw [h] at hpzero; exact equation_endpoint_signs.2.ne hpzero
  · intro x hx hz
    rcases lt_trichotomy x p with h | h | h
    · exact False.elim ((equation_sign_before hp₀ hpzero hx.1 h).ne' hz)
    · exact h
    · exact False.elim ((equation_sign_after hp₀ hpzero h hx.2).ne hz)
  · intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hmono : StrictMonoOn entropyScore (Ioc (0:ℝ) p) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioc 0 p) (hscore.mono fun _ hy => hy.1)
        intro y hy
        rw [interior_Ioc] at hy
        rw [(score_deriv ⟨hy.1, hy.2.trans hp₀.2⟩).deriv]
        have hy₀ := hy.1
        exact div_pos (equation_sign_before hp₀ hpzero hy₀ hy.2) (by positivity)
      exact hmono ⟨hx.1,h.le⟩ ⟨hp₀.1,le_rfl⟩ h
    · have hanti : StrictAntiOn entropyScore (Icc p 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc p 1)
          (hscore.mono fun _ hy => hp₀.1.trans_le hy.1)
        intro y hy
        rw [interior_Icc] at hy
        have hy₀ := hp₀.1.trans hy.1
        rw [(score_deriv ⟨hy₀,hy.2⟩).deriv]
        exact div_neg_of_neg_of_pos (equation_sign_after hp₀ hpzero hy.1 hy.2) (by positivity)
      exact hanti ⟨le_rfl,hp₀.2.le⟩ ⟨h.le,hx.2⟩ h

theorem criticalEquation_eq_deriv {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    criticalEquation p = 2*p*deriv binEntropy p - binEntropy p := by
  rw [(hasDerivAt_binEntropy hp.1.ne' hp.2.ne).deriv]
  simp only [criticalEquation, binEntropy, log_inv]
  ring

theorem criticalDensity_identities {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : criticalEquation p = 0) :
    -log (1-p) = binEntropy p / 2 ∧
      log (stepRatio p) = binEntropy p / (2*p) ∧
      log (stepRatio p) = 1 / (degreeConstant p * binEntropy p) := by
  have h₁ : 0 < 1-p := by linarith [hp.2]
  have hb := binEntropy_pos hp.1 hp.2
  have hl : log (stepRatio p) = log (1-p) - log p := log_div h₁.ne' hp.1.ne'
  have hg := hz
  unfold criticalEquation at hg
  have hform : binEntropy p = -p*log p - (1-p)*log (1-p) := by
    simp only [binEntropy, log_inv]
    ring
  have hquot : log (stepRatio p) = binEntropy p / (2*p) := by
    rw [hl, eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.1.ne'), hform]
    linear_combination hg
  refine ⟨?_,hquot,?_⟩
  · rw [hform]
    linarith only [hg]
  · rw [hquot, degreeConstant]
    field_simp [hp.1.ne', hb.ne']

theorem criticalConstants_positive {p : ℝ} (hp : p ∈ Ioo (1/5:ℝ) (1/4)) :
    0 < degreeConstant p ∧ 0 < stepRatio p ∧ 0 < centerShift p ∧ 0 < logarithmicShift p := by
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have h₁ : 0 < 1 - p := by linarith
  have hh := binEntropy_pos hp₀ hp₁
  have hc : 0 < degreeConstant p := by unfold degreeConstant; positivity
  have he : exp 1 ≤ (11/4:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hl : binEntropy p ≤ (7/10:ℝ) := by
    linarith [binEntropy_le_log_two (p := p), Real.log_two_lt_d9]
  have hpref : exp 1 * binEntropy p < 2 := by
    calc
      _ ≤ (11/4:ℝ)*(7/10) := mul_le_mul he hl hh.le (by norm_num)
      _ < 2 := by norm_num
  have hcentral : 0 < log (2/(exp 1 * binEntropy p)) :=
    log_pos ((one_lt_div (by positivity)).2 hpref)
  exact ⟨hc, div_pos h₁ hp₀, by unfold centerShift; exact add_pos hcentral (by positivity),
    by unfold logarithmicShift; positivity⟩

private theorem entropy_at_fifth : binEntropy (1/5:ℝ) = log 5 - (4/5)*log 4 := by
  have ha : 1-(1/5:ℝ) = 4/5 := by norm_num
  simp only [binEntropy, log_inv, ha, log_one_fifth,
    log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  ring

private theorem entropy_at_fourth : binEntropy (1/4:ℝ) = log 4 - (3/4)*log 3 := by
  have ha : 1-(1/4:ℝ) = 3/4 := by norm_num
  simp only [binEntropy, log_inv, ha, log_one_fourth,
    log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
  ring

theorem criticalEntropyInequalities {p : ℝ} (hp : p ∈ Ioo (1/5:ℝ) (1/4)) :
    binEntropy p/2 > binEntropy (1/5)/2 ∧ binEntropy (1/5)/2 > log 2/4 ∧
      3*binaryRenyiTwo (1/5) > 2*binEntropy (1/4) := by
  have hmono := binEntropy_strictMonoOn
    (show (1/5:ℝ) ∈ Icc 0 2⁻¹ by norm_num)
    (show p ∈ Icc 0 2⁻¹ from ⟨by linarith [hp.1], by linarith [hp.2]⟩) hp.1
  refine ⟨by linarith, ?_, ?_⟩
  · have hpow := Real.log_lt_log (by positivity : 0 < (2:ℝ)^21)
      (by norm_num : (2:ℝ)^21 < (5:ℝ)^10)
    have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
    simp only [log_pow, Nat.cast_ofNat] at hpow
    rw [entropy_at_fifth,h4]
    linarith
  · have hpow := Real.log_lt_log (by positivity : 0 < (4:ℝ)^4/(3:ℝ)^3)
      (by norm_num : (4:ℝ)^4/(3:ℝ)^3 < ((25:ℝ)/17)^6)
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_pow] at hpow
    have hrenyi : binaryRenyiTwo (1/5:ℝ) = log (25/17) := by
      unfold binaryRenyiTwo
      rw [show (1/5:ℝ)^2+(1-1/5)^2=17/25 by norm_num,
        show (25/17:ℝ) = (17/25)⁻¹ by norm_num, log_inv]
    rw [hrenyi, entropy_at_fourth]
    norm_num at hpow
    linarith

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
