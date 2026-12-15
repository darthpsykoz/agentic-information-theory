import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationShape
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.RowDeletion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The small-noise limit in Proposition 1(3). -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The noiseless profile of the deletion exponent on the normalized
pool-size interval. -/
noncomputable def noiselessRowDeletion (θ x : ℝ) : ℝ :=
  x * (-Real.log (1 - Real.exp (-x))) / θ

private theorem eventual_positive_small_noise :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), p ∈ Ioo (0:ℝ) (1/2) := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    nhdsWithin_le_nhds] with p hp hp'
  exact ⟨hp, hp'⟩

private theorem tiltGain_power_formula {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    tiltGain p s = 1 - (1-p)^(1-s)*p^s - p^(1-s)*(1-p)^s := by
  have hp₁ : 0 < 1-p := sub_pos.mpr hp.2
  unfold tiltGain logLikelihoodStep
  rw [Real.log_div hp₁.ne' hp.1.ne']
  have hUp : (1-p) * Real.exp (-s*(Real.log (1-p)-Real.log p)) = (1-p)^(1-s)*p^s := calc
    _ = Real.exp (Real.log (1-p) + -s*(Real.log (1-p)-Real.log p)) := by
      rw [Real.exp_add, Real.exp_log hp₁]
    _ = _ := by
      rw [Real.rpow_def_of_pos hp₁, Real.rpow_def_of_pos hp.1, ← Real.exp_add]
      congr 1
      ring
  have hDown : p * Real.exp (s*(Real.log (1-p)-Real.log p)) = p^(1-s)*(1-p)^s := calc
    _ = Real.exp (Real.log p + s*(Real.log (1-p)-Real.log p)) := by
      rw [Real.exp_add, Real.exp_log hp.1]
    _ = _ := by
      rw [Real.rpow_def_of_pos hp.1, Real.rpow_def_of_pos hp₁, ← Real.exp_add]
      congr 1
      ring
  rw [hUp, hDown]

private theorem fixed_tiltGain_tendsto_one {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p : ℝ => tiltGain p s) (𝓝[>] 0) (𝓝 1) := by
  let G (p : ℝ) : ℝ := 1 - (1-p)^(1-s)*p^s - p^(1-s)*(1-p)^s
  have h0 : G 0 = 1 := by
    simp [G, Real.zero_rpow hs.1.ne', Real.zero_rpow (sub_pos.mpr hs.2).ne']
  have hPower : Continuous (fun p : ℝ => p^(1-s)) := Real.continuous_rpow_const (sub_nonneg.mpr hs.2.le)
  have hPower' : Continuous (fun p : ℝ => p^s) := Real.continuous_rpow_const hs.1.le
  have hAff : Continuous (fun p : ℝ => 1-p) := continuous_const.sub continuous_id
  have hC : Continuous G := (continuous_const.sub ((hPower.comp hAff).mul hPower')).sub
    (hPower.mul (hPower'.comp hAff))
  have hT : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hC.continuousAt.continuousWithinAt
  rw [h0] at hT
  refine hT.congr' ?_
  filter_upwards [eventual_positive_small_noise] with p hp
  exact (tiltGain_power_formula ⟨hp.1, hp.2.trans (by norm_num)⟩ s).symm

private theorem exp_neg_le_half {x : ℝ} (hx : Real.log 2 ≤ x) : Real.exp (-x) ≤ 1/2 := by
  calc
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private theorem tiltGain_le_one {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (s : ℝ) : tiltGain p s ≤ 1 := by
  unfold tiltGain
  exact (sub_le_self _ (mul_nonneg hp.1.le (Real.exp_pos _).le)).trans
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hp.2.le) (Real.exp_pos _).le))

private theorem noiseless_row_term_bounds {θ p x s : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (Real.log 2) 1) (hs : 0 ≤ s) :
    let J := x * logMoment p s (Real.exp (-x)) / (θ+s*(1-θ))
    J ≤ noiselessRowDeletion θ x ∧
    noiselessRowDeletion θ x - J ≤ (1-tiltGain p s)/θ+s/θ^2 := by
  let q := Real.exp (-x)
  let a := tiltGain p s
  let b := θ+s*(1-θ)
  let g := -Real.log (1-q*a)
  let G := -Real.log (1-q)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 1/2 := exp_neg_le_half hx.1
  have ha : a ≤ 1 := tiltGain_le_one ⟨hp.1, hp.2.trans (by norm_num)⟩ _
  have hB : θ ≤ b := le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hθ.2.le))
  have hb : 0 < b := hθ.1.trans_le hB
  have hx₀ : 0 ≤ x := (Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans hx.1
  have hqG : 0 < 1-q := by linarith
  have hArg : 1-q ≤ 1-q*a := by linarith [mul_le_mul_of_nonneg_left ha hq₀]
  have hArg₁ : 0 < 1-q*a := hqG.trans_le hArg
  have hgG : g ≤ G := neg_le_neg (Real.log_le_log hqG hArg)
  have hG : 0 ≤ G := neg_nonneg.mpr (Real.log_nonpos hqG.le (by linarith))
  have hG₁ : G ≤ 1 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/2) (by linarith : (1/2:ℝ)≤1-q)
    rw [one_div, Real.log_inv] at h
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [G]
    linarith
  have hDiff : G-g ≤ 1-a := calc
    _ = Real.log ((1-q*a)/(1-q)) := by
      rw [Real.log_div hArg₁.ne' hqG.ne']
      dsimp [g,G]
      ring
    _ ≤ (1-q*a)/(1-q)-1 := Real.log_le_sub_one_of_pos (div_pos hArg₁ hqG)
    _ = q*(1-a)/(1-q) := by field_simp [hqG.ne']; ring
    _ ≤ _ := by
      apply (div_le_iff₀ hqG).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (show q ≤ 1-q by linarith) (sub_nonneg.mpr ha)]
  change x*g/b ≤ x*G/θ ∧ x*G/θ-x*g/b ≤ _
  constructor
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgG hx₀) hb.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hx₀ hG) hθ.1 hB)
  have hFirst : x*(G-g)/b ≤ (1-a)/θ := calc
    _ ≤ (1-a)/b := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hgG) hx.2).trans hDiff
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr ha) hθ.1 hB
  have hSecond : x*G*(s*(1-θ))/(θ*b) ≤ s/θ^2 := calc
    _ ≤ s/(θ*b) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hθ.1.le hb.le)
      have hu : x*G ≤ 1 := (mul_le_of_le_one_left hG hx.2).trans hG₁
      have hv : 0 ≤ s*(1-θ) := mul_nonneg hs (sub_nonneg.mpr hθ.2.le)
      exact (mul_le_of_le_one_left hv hu).trans (mul_le_of_le_one_right hs (by linarith [hθ.1]))
    _ ≤ _ := div_le_div_of_nonneg_left hs (sq_pos_of_pos hθ.1)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hB hθ.1.le)
  calc
    _ = x*(G-g)/b + x*G*(s*(1-θ))/(θ*b) := by
      field_simp [hθ.1.ne', hb.ne']
      dsimp [b]
      ring
    _ ≤ _ := add_le_add hFirst hSecond

private theorem rowDeletion_noiseless_bounds {θ p x : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (Real.log 2) 1)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    rowDeletion θ p x ≤ noiselessRowDeletion θ x ∧
      noiselessRowDeletion θ x - rowDeletion θ p x ≤ (1-tiltGain p s)/θ+s/θ^2 := by
  let J (t:ℝ) := x * logMoment p t (Real.exp (-x)) / (θ+t*(1-θ))
  let S := J '' Icc (0:ℝ) (1/2)
  have hUpper : ∀ z ∈ S, z ≤ noiselessRowDeletion θ x := by
    rintro _ ⟨t, ht, rfl⟩
    exact (noiseless_row_term_bounds hθ hp hx ht.1).1
  have hMem : J s ∈ S := ⟨s, hs, rfl⟩
  change sSup S ≤ _ ∧ _ - sSup S ≤ _
  exact ⟨csSup_le ⟨_, hMem⟩ hUpper,
    (sub_le_sub_left (le_csSup ⟨_, hUpper⟩ hMem) _).trans (noiseless_row_term_bounds hθ hp hx hs.1).2⟩

/-- Uniform convergence of the deletion exponent to the noiseless
profile for every fixed strictly interior sparsity exponent. -/
theorem rowDeletion_tendsto_noiseless_uniform {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (Real.log 2) 1,
      |rowDeletion θ p x - noiselessRowDeletion θ x| < ε := by
  intro ε hε
  let s := min (1/2:ℝ) (ε*θ^2/4)
  have hs₀ : 0 < s := by
    apply lt_min (by norm_num)
    exact div_pos (mul_pos hε (sq_pos_of_pos hθ.1)) (by norm_num)
  have hs₁ : s ≤ 1/2 := min_le_left _ _
  have hS : s/θ^2 ≤ ε/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hθ.1)).mpr
    have h := min_le_right (1/2:ℝ) (ε*θ^2/4)
    dsimp [s]
    linarith
  have hpThin : ∀ᶠ p : ℝ in 𝓝[>] 0, 1-ε*θ/2 < tiltGain p s := by
    apply (fixed_tiltGain_tendsto_one ⟨hs₀, hs₁.trans_lt (by norm_num)⟩).eventually_const_lt
    linarith [mul_pos hε hθ.1]
  filter_upwards [eventual_positive_small_noise, hpThin] with p hp hP x hx
  obtain ⟨hUpper, hLower⟩ := rowDeletion_noiseless_bounds hθ hp hx s ⟨hs₀.le, hs₁⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hUpper), neg_sub]
  have hBias : (1-tiltGain p s)/θ < ε/2 := by
    apply (div_lt_iff₀ hθ.1).mpr
    linarith
  linarith

private noncomputable def halfIntervalComparison (z : ℝ) : ℝ :=
  z*Real.log z - (1-z)*Real.log (1-z)

private theorem halfIntervalComparison_deriv {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    deriv halfIntervalComparison z = Real.log z + Real.log (1-z) + 2 := by
  have h₁ := Real.hasDerivAt_mul_log hz.1.ne'
  have h₂ := (Real.hasDerivAt_mul_log (sub_pos.mpr hz.2).ne').comp z ((hasDerivAt_id z).const_sub 1)
  have h : HasDerivAt halfIntervalComparison (Real.log z + Real.log (1-z) + 2) z := by
    convert h₁.sub h₂ using 1
    · rfl
    · ring
  exact h.deriv

private theorem halfIntervalComparison_neg {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    halfIntervalComparison z < 0 := by
  have hc : Continuous halfIntervalComparison :=
    Real.continuous_mul_log.sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hconv : StrictConvexOn ℝ (Icc (0:ℝ) (1/2)) halfIntervalComparison := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) hc.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    have hy₁ : y < 1 := hy.2.trans (by norm_num)
    have h₂ := (Real.hasDerivAt_log hy.1.ne').add
      ((Real.hasDerivAt_log (sub_pos.mpr hy₁).ne').comp y ((hasDerivAt_id y).const_sub 1))
    have hd : HasDerivAt (deriv halfIntervalComparison) (y⁻¹-(1-y)⁻¹) y := by
      have h₃ : HasDerivAt (fun t => Real.log t+Real.log (1-t)+2) (y⁻¹-(1-y)⁻¹) y := by
        simpa [Function.comp_def, sub_eq_add_neg] using h₂.add_const 2
      apply h₃.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hy.1 hy₁] with v hv
      exact halfIntervalComparison_deriv hv
    change 0 < deriv (deriv halfIntervalComparison) y
    rw [hd.deriv]
    exact sub_pos.mpr (inv_strictAnti₀ hy.1 (by linarith [hy.2]))
  obtain ⟨_, hConv⟩ := hconv
  have h := hConv (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
    (show (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num) (by norm_num : (0:ℝ) ≠ 1/2)
    (a := 1-2*z) (b := 2*z) (by linarith [hz.2]) (by linarith [hz.1]) (by ring)
  have hzEq : (1-2*z) • (0:ℝ) + (2*z) • (1/2:ℝ) = z := by simp [smul_eq_mul]; ring
  have hzero : halfIntervalComparison 0 = 0 := by simp [halfIntervalComparison]
  have hhalf : halfIntervalComparison (1/2:ℝ) = 0 := by unfold halfIntervalComparison; norm_num
  rw [hzEq,hzero,hhalf] at h
  simpa using h

private theorem noiselessRowDeletion_continuousAt {θ x : ℝ} (hx : x ∈ Icc (Real.log 2) 1) :
    ContinuousAt (noiselessRowDeletion θ) x := by
  have hExp : Continuous (fun y : ℝ => 1 - Real.exp (-y)) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hNe : 1 - Real.exp (-x) ≠ 0 := by linarith [exp_neg_le_half hx.1]
  have hInner : ContinuousAt (fun y : ℝ => 1 - Real.exp (-y)) x := hExp.continuousAt
  have hLog : ContinuousAt (fun y : ℝ => Real.log (1 - Real.exp (-y))) x := hInner.log hNe
  unfold noiselessRowDeletion
  exact (continuousAt_id.mul hLog.neg).div_const _

/-- The limiting deletion profile is strictly decreasing across the
admissible pool-size interval. -/
theorem noiselessRowDeletion_strictAntiOn {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (noiselessRowDeletion θ) (Icc (Real.log 2) 1) := by
  have hCont : ContinuousOn (noiselessRowDeletion θ) (Icc (Real.log 2) 1) :=
    fun _ hx => (noiselessRowDeletion_continuousAt hx).continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCont
  intro x hx
  rw [interior_Icc] at hx
  let q := Real.exp (-x)
  have hq : q ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨Real.exp_pos _, ?_⟩
    calc
      _ < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith [hx.1])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hq₁ : 0 < 1-q := by linarith [hq.2]
  have hLog := (Real.hasDerivAt_log hq₁.ne').comp x (((hasDerivAt_neg x).exp).const_sub 1)
  have hD : HasDerivAt (noiselessRowDeletion θ) ((-Real.log (1-q)-x*(q/(1-q)))/θ) x := by
    convert ((hasDerivAt_id x).mul hLog.neg).div_const θ using 1
    · rfl
    · simp only [q, Function.comp_def, id_eq, Pi.neg_apply]
      ring
  rw [hD.deriv]
  apply div_neg_of_neg_of_pos _ hθ
  have hPhi := halfIntervalComparison_neg hq
  have hEq : (-Real.log (1-q)-x*(q/(1-q)))*(1-q) = halfIntervalComparison q := by
    unfold halfIntervalComparison
    have hL : Real.log q = -x := Real.log_exp _
    rw [hL]
    field_simp [hq₁.ne']
    ring
  rw [← hEq] at hPhi
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg h hq₁.le)) hPhi

private theorem log_two_mem_poolInterval : Real.log 2 ∈ Icc (Real.log 2) 1 :=
  ⟨le_rfl, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem noiselessRowDeletion_at_log_two (θ : ℝ) :
    noiselessRowDeletion θ (Real.log 2) = (Real.log 2)^2/θ := by
  unfold noiselessRowDeletion
  rw [Real.exp_neg, Real.exp_log (by norm_num),
    show (1-(2:ℝ)⁻¹) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- Pointwise form of the uniform noiseless deletion limit. -/
theorem rowDeletion_tendsto_noiseless {θ x : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (Real.log 2) 1) :
    Tendsto (fun p : ℝ => rowDeletion θ p x) (𝓝[>] 0) (𝓝 (noiselessRowDeletion θ x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (rowDeletion_tendsto_noiseless_uniform hθ ε hε).mono fun p hp => by
    simpa only [Real.dist_eq] using hp x hx

/-- Along any convergent pool-size path within the admissible interval,
the deletion exponent converges to the noiseless profile at its limit. -/
theorem rowDeletion_tendsto_noiseless_along {θ x₀ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hx₀ : x₀ ∈ Icc (Real.log 2) 1) {x : ℝ → ℝ}
    (hT : Tendsto x (𝓝[>] 0) (𝓝 x₀))
    (hMem : ∀ᶠ p : ℝ in 𝓝[>] 0, x p ∈ Icc (Real.log 2) 1) :
    Tendsto (fun p => rowDeletion θ p (x p)) (𝓝[>] 0) (𝓝 (noiselessRowDeletion θ x₀)) := by
  have hC : Tendsto (fun p => noiselessRowDeletion θ (x p)) (𝓝[>] 0)
      (𝓝 (noiselessRowDeletion θ x₀)) :=
    (noiselessRowDeletion_continuousAt hx₀).tendsto.comp hT
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [rowDeletion_tendsto_noiseless_uniform hθ (ε/2) (half_pos hε), hMem,
    Metric.tendsto_nhds.mp hC (ε/2) (half_pos hε)] with p hU hP hC'
  have hU' := hU (x p) hP
  rw [← Real.dist_eq] at hU'
  exact (dist_triangle _ (noiselessRowDeletion θ (x p)) _).trans_lt (by linarith)

/-- The observation information converges along any convergent pool-size path. -/
theorem rowInformation_tendsto_noiseless_along {x₀ : ℝ} {x : ℝ → ℝ}
    (hT : Tendsto x (𝓝[>] 0) (𝓝 x₀)) :
    Tendsto (fun p => rowInformation p (x p)) (𝓝[>] 0) (𝓝 (Real.binEntropy (Real.exp (-x₀)))) := by
  have hP : Tendsto (fun p : ℝ => p) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun p => Real.exp (-x p)) (𝓝[>] 0) (𝓝 (Real.exp (-x₀))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hT.neg
  have hMix : Tendsto (fun p => p+(1-2*p)*Real.exp (-x p)) (𝓝[>] 0) (𝓝 (Real.exp (-x₀))) := by
    simpa only [mul_zero, sub_zero, one_mul, zero_add] using
      hP.add (((tendsto_const_nhds (x := (1:ℝ))).sub (hP.const_mul 2)).mul hX)
  have hH := Real.binEntropy_continuous.continuousAt.tendsto.comp hMix
  have hZero := Real.binEntropy_continuous.continuousAt.tendsto.comp hP
  unfold rowInformation
  simp only [binaryEntropy_eq_binEntropy]
  simpa only [Function.comp_apply, Real.binEntropy_zero, sub_zero] using hH.sub hZero

/-- The two phase margins along a pool-size path converging to the balanced
pool size, in the same normalizations as the threshold. -/
theorem noiseless_balance_margins_along {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) {x : ℝ → ℝ}
    (hT : Tendsto x (𝓝[>] 0) (𝓝 (Real.log 2)))
    (hMem : ∀ᶠ p : ℝ in 𝓝[>] 0, x p ∈ Icc (Real.log 2) 1) :
    Tendsto (fun p => rowInformation p (x p)/(1-θ)) (𝓝[>] 0) (𝓝 (Real.log 2/(1-θ))) ∧
    Tendsto (fun p => rowDeletion θ p (x p)) (𝓝[>] 0) (𝓝 ((Real.log 2)^2/θ)) := by
  have hH := rowInformation_tendsto_noiseless_along hT
  have hHalf : Real.binEntropy ((2:ℝ)⁻¹) = Real.log 2 := Real.binEntropy_eq_log_two.mpr rfl
  rw [Real.exp_neg, Real.exp_log (by norm_num), hHalf] at hH
  refine ⟨hH.div_const _, ?_⟩
  rw [← noiselessRowDeletion_at_log_two]
  exact rowDeletion_tendsto_noiseless_along hθ log_two_mem_poolInterval hT hMem

/-- The variational threshold from the paper, stated here through its
supremum formula so this support module is independent of the package entry. -/
noncomputable def noiselessLimitThreshold (θ p : ℝ) : ℝ :=
  sSup ((fun x => min (rowInformation p x / (1-θ)) (rowDeletion θ p x)) '' Icc (Real.log 2) 1)

/-- The threshold constant in Proposition 1(3) recovers the printed
noiseless expression. -/
theorem threshold_tendsto_noiseless_formula {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    Tendsto (noiselessLimitThreshold θ) (𝓝[>] 0) (𝓝 (min (Real.log 2/(1-θ)) ((Real.log 2)^2/θ))) := by
  let U := min (Real.log 2/(1-θ)) ((Real.log 2)^2/θ)
  have hUpper (p : ℝ) (hp : p ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (hx : x ∈ Icc (Real.log 2) 1) :
      min (rowInformation p x/(1-θ)) (rowDeletion θ p x) ≤ U := by
    have hI : rowInformation p x ≤ Real.log 2 := by
      unfold rowInformation
      simp only [binaryEntropy_eq_binEntropy]
      linarith [Real.binEntropy_le_log_two (p := p+(1-2*p)*Real.exp (-x)),
        Real.binEntropy_nonneg hp.1.le (hp.2.le.trans (by norm_num))]
    have hD := (rowDeletion_noiseless_bounds hθ hp hx 0 (by norm_num)).1
    have hM := (noiselessRowDeletion_strictAntiOn hθ.1).antitoneOn log_two_mem_poolInterval hx hx.1
    rw [noiselessRowDeletion_at_log_two] at hM
    exact min_le_min (div_le_div_of_nonneg_right hI (sub_nonneg.mpr hθ.2.le)) (hD.trans hM)
  have hBounds : ∀ᶠ p : ℝ in 𝓝[>] 0,
      min (rowInformation p (Real.log 2)/(1-θ)) (rowDeletion θ p (Real.log 2)) ≤ noiselessLimitThreshold θ p ∧
      noiselessLimitThreshold θ p ≤ U := by
    filter_upwards [eventual_positive_small_noise] with p hp
    let S := (fun x => min (rowInformation p x/(1-θ)) (rowDeletion θ p x)) '' Icc (Real.log 2) 1
    have hM : min (rowInformation p (Real.log 2)/(1-θ)) (rowDeletion θ p (Real.log 2)) ∈ S :=
      ⟨Real.log 2, log_two_mem_poolInterval, rfl⟩
    have hS : ∀ z ∈ S, z ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact hUpper p hp x hx
    exact ⟨le_csSup ⟨U, hS⟩ hM, csSup_le ⟨_, hM⟩ hS⟩
  have hI : Tendsto (fun p : ℝ => rowInformation p (Real.log 2)/(1-θ)) (𝓝[>] 0) (𝓝 (Real.log 2/(1-θ))) := by
    simp_rw [rowInformation_at_balanced, binaryEntropy_eq_binEntropy]
    have hT : Tendsto Real.binEntropy (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hT : Tendsto Real.binEntropy (𝓝[>] (0:ℝ)) (𝓝 (Real.binEntropy 0)) :=
        Real.binEntropy_continuous.continuousAt.continuousWithinAt
      simpa only [Real.binEntropy_zero] using hT
    simpa only [sub_zero] using (tendsto_const_nhds.sub hT).div_const (1-θ)
  have hD := rowDeletion_tendsto_noiseless hθ log_two_mem_poolInterval
  rw [noiselessRowDeletion_at_log_two] at hD
  exact (hI.min hD).squeeze' tendsto_const_nhds
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

/-- A maximizing pool size for the deletion exponent approaches the
left endpoint as the noise vanishes. -/
theorem deletion_maximizer_tendsto_log_two {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (xOpt : ℝ → ℝ)
    (hOpt : ∀ᶠ p : ℝ in 𝓝[>] 0, xOpt p ∈ Icc (Real.log 2) 1 ∧
      IsMaxOn (rowDeletion θ p) (Icc (Real.log 2) 1) (xOpt p)) :
    Tendsto xOpt (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_cases hQ : Real.log 2 + ε ≤ 1
  · have hQ' : Real.log 2 + ε ∈ Icc (Real.log 2) 1 := ⟨by linarith, hQ⟩
    let Δ := noiselessRowDeletion θ (Real.log 2) - noiselessRowDeletion θ (Real.log 2 + ε)
    have hΔ : 0 < Δ := sub_pos.mpr (noiselessRowDeletion_strictAntiOn hθ.1
      log_two_mem_poolInterval hQ' (by linarith))
    filter_upwards [hOpt, eventual_positive_small_noise, rowDeletion_tendsto_noiseless_uniform hθ Δ hΔ]
      with p hp hP hNear
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
    by_contra! hFar
    have hAnti := (noiselessRowDeletion_strictAntiOn hθ.1).antitoneOn hQ' hp.1 (by linarith)
    have hUpper := (rowDeletion_noiseless_bounds hθ hP hp.1 0 (by norm_num)).1
    have hMax := (isMaxOn_iff.mp hp.2) _ log_two_mem_poolInterval
    have hLeft := (abs_lt.mp (hNear _ log_two_mem_poolInterval)).1
    dsimp [Δ] at hLeft
    linarith
  · filter_upwards [hOpt] with p hp
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
    linarith [hp.1.2]

run_cmd do
  for result in #[``rowDeletion_tendsto_noiseless_uniform, ``noiselessRowDeletion_strictAntiOn,
      ``rowDeletion_tendsto_noiseless, ``rowDeletion_tendsto_noiseless_along,
      ``rowInformation_tendsto_noiseless_along, ``noiseless_balance_margins_along,
      ``threshold_tendsto_noiseless_formula, ``deletion_maximizer_tendsto_log_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
