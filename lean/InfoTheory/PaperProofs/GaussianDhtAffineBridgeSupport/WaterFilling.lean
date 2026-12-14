import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The exact scalar objective and its derivative for Gaussian TAD water-filling. -/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The conditional variance parameter in the manuscript's scalar Gaussian objective. -/
def bridgeVariance (a t : ℝ) : ℝ := 1 - a^2 + a^2*t

/-- The correlation coefficient in the exponent of the alternative Gaussian law. -/
noncomputable def bridgeCoupling (b : ℝ) : ℝ := b / (1 - b^2)

/-- The optimizing scalar covariance in the manuscript's Gaussian objective. -/
noncomputable def bridgeCovariance (a b t : ℝ) : ℝ :=
  2 * bridgeCoupling b * t * bridgeVariance a t /
    (1 + Real.sqrt (1 + 4 * bridgeCoupling b ^ 2 * t * bridgeVariance a t))

/-- The manuscript's exact scalar Gaussian Han functional, in nats. -/
noncomputable def gaussianHanValue (a b t : ℝ) : ℝ :=
  bridgeCoupling b * (b - a * (1 - t) - bridgeCovariance a b t) +
    (1/2) * Real.log (t * (1 - b^2) / (t * bridgeVariance a t - bridgeCovariance a b t ^ 2))

/-- The marginal rate gain for the scalar TAD objective. -/
noncomputable def tadMarginal (b r : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * bridgeCoupling b ^ 2 * Real.exp (-2*r)) - 1) / 2

private theorem tadMarginal_nonneg (b r : ℝ) : 0 ≤ tadMarginal b r := by
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + 4 * bridgeCoupling b ^ 2 * Real.exp (-2*r)) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold tadMarginal
  linarith

theorem tadMarginal_identity (b r : ℝ) :
    tadMarginal b r * (tadMarginal b r + 1) = bridgeCoupling b ^ 2 * Real.exp (-2*r) := by
  unfold tadMarginal
  nlinarith [Real.sq_sqrt (by positivity :
    0 ≤ 1 + 4 * bridgeCoupling b ^ 2 * Real.exp (-2*r))]

theorem tadMarginal_pos {b : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) (r : ℝ) :
    0 < tadMarginal b r := by
  have hk : bridgeCoupling b ≠ 0 := div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁))
  have hp : 0 < bridgeCoupling b ^ 2 * Real.exp (-2*r) := by positivity
  have hid := tadMarginal_identity b r
  rcases (tadMarginal_nonneg b r).lt_or_eq with h | h
  · exact h
  · rw [← h, zero_mul] at hid
    linarith

/-- Rewriting the exact Gaussian functional for independent null marginals. -/
theorem gaussianHanValue_tad_eq (b r : ℝ) :
    gaussianHanValue 0 b (Real.exp (-2*r)) =
      bridgeCoupling b * b - tadMarginal b r +
        (1/2) * Real.log ((1 - b^2) * (1 + tadMarginal b r)) := by
  let K := bridgeCoupling b
  let t := Real.exp (-2*r)
  let s := Real.sqrt (1 + 4 * K^2 * t)
  let z := tadMarginal b r
  let u := bridgeCovariance 0 b t
  have ht : 0 < t := Real.exp_pos _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1 + 4*K^2*t := Real.sq_sqrt (by positivity)
  have hz : z = (s-1)/2 := rfl
  have hu : u = 2*K*t / (1+s) := by simp [u, bridgeCovariance, bridgeVariance, K, s]
  have hden : 1 + s ≠ 0 := by linarith
  have h1 : u * (1 + z) = K*t := by
    rw [hu, hz]
    field_simp
    ring
  have h2 : K*u = z := by
    rw [hu, hz]
    field_simp
    nlinarith only [hs2]
  have hd : (t - u^2) * (1+z) = t := by
    calc
      _ = t*(1+z) - u*(u*(1+z)) := by ring
      _ = t*(1+z) - (K*u)*t := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  have hdne : t - u^2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact ht.ne' hd.symm
  have hratio : t*(1-b^2)/(t-u^2) = (1-b^2)*(1+z) := by
    apply (div_eq_iff hdne).2
    linear_combination -(1-b^2)*hd
  change K * (b - 0*(1-t) - u) + (1/2) *
    Real.log (t*(1-b^2)/(t*bridgeVariance 0 t-u^2)) = _
  rw [show bridgeVariance 0 t = 1 by simp [bridgeVariance], mul_one, hratio]
  change K * (b - 0*(1-t) - u) + _ = K*b - z + _
  rw [zero_mul, sub_zero, mul_sub, h2]

/-- The exact derivative used for the water-filling KKT equations. -/
theorem hasDerivAt_gaussianHanValue_tad {b : ℝ} (hb : b^2 < 1) (r : ℝ) :
    HasDerivAt (fun r => gaussianHanValue 0 b (Real.exp (-2*r))) (tadMarginal b r) r := by
  let K := bridgeCoupling b
  let t := Real.exp (-2*r)
  let z := tadMarginal b r
  let s := Real.sqrt (1 + 4*K^2*t)
  have ht : 0 < t := Real.exp_pos _
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hz : 0 ≤ z := tadMarginal_nonneg b r
  have h1 : K^2*t = z*(z+1) := (tadMarginal_identity b r).symm
  have h2 : s = 2*z + 1 := by change s = 2*((s-1)/2)+1; ring
  have he : HasDerivAt (fun x : ℝ => Real.exp (-2*x)) (t * (-2)) r := by
    simpa [t] using (((hasDerivAt_id r).const_mul (-2 : ℝ)).exp)
  have harg : HasDerivAt (fun x : ℝ => 1+4*K^2*Real.exp (-2*x)) (4*K^2*(t*(-2))) r :=
    (he.const_mul (4*K^2)).const_add 1
  have hzr : HasDerivAt (tadMarginal b) (-(2*K^2*t)/s) r := by
    have hraw := ((harg.sqrt (by positivity)).sub_const 1).div_const 2
    convert hraw using 1
    · rfl
    · change -(2*K^2*t)/s = (4*K^2*(t*(-2))/(2*s))/2
      ring
  have hprodpos : 0 < (1-b^2)*(1+z) := mul_pos (sub_pos.mpr hb) (by linarith)
  have hlog := ((hzr.const_add 1).const_mul (1-b^2)).log hprodpos.ne'
  have hf := ((hzr.const_sub (K*b))).add (hlog.const_mul (1/2))
  rw [show (fun r => gaussianHanValue 0 b (Real.exp (-2*r))) =
      (fun r => K*b - tadMarginal b r + (1/2) * Real.log ((1-b^2)*(1+tadMarginal b r))) from
      funext (gaussianHanValue_tad_eq b)]
  convert hf using 1
  change z = - (-(2*K^2*t)/s) + (1/2) * ((1-b^2) * (-(2*K^2*t)/s) / ((1-b^2)*(1+z)))
  rw [show 2*K^2*t = 2*(z*(z+1)) by linarith only [congrArg (2 * ·) h1], h2]
  field_simp [sub_ne_zero.mpr (ne_of_gt hb), show 1+z ≠ 0 by linarith, show 2*z+1 ≠ 0 by linarith]
  <;> ring

theorem tadMarginal_strictAnti {b : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) :
    StrictAnti (tadMarginal b) := by
  intro x y hxy
  have hk : bridgeCoupling b ≠ 0 := div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁))
  have he : Real.exp (-2*y) < Real.exp (-2*x) := Real.exp_lt_exp.mpr (by linarith)
  have h4 : 0 < 4 * bridgeCoupling b ^ 2 := by positivity
  have harg : 1 + 4 * bridgeCoupling b ^ 2 * Real.exp (-2*y) <
      1 + 4 * bridgeCoupling b ^ 2 * Real.exp (-2*x) := by
    linarith only [mul_lt_mul_of_pos_left he h4]
  have hs := Real.sqrt_lt_sqrt (by positivity) harg
  unfold tadMarginal
  linarith

private theorem tad_objective_support {b : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) (x y : ℝ) :
    gaussianHanValue 0 b (Real.exp (-2*y)) - gaussianHanValue 0 b (Real.exp (-2*x)) ≤
      tadMarginal b x * (y-x) := by
  let f := fun r : ℝ => gaussianHanValue 0 b (Real.exp (-2*r))
  have hf (r : ℝ) := hasDerivAt_gaussianHanValue_tad hb₁ r
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun r => (hf r).continuousAt)
  have hm := tadMarginal_strictAnti hb hb₁
  change f y - f x ≤ _
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨u, hu, hmean⟩ := exists_hasDerivAt_eq_slope f (tadMarginal b) hxy hc.continuousOn
      (fun r _ => hf r)
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp (hmean ▸ hm.antitone hu.1.le)
  · simp
  · obtain ⟨u, hu, hmean⟩ := exists_hasDerivAt_eq_slope f (tadMarginal b) hyx hc.continuousOn
      (fun r _ => hf r)
    have hmul := (le_div_iff₀ (sub_pos.mpr hyx)).mp (hmean ▸ hm.antitone hu.2.le)
    linarith only [hmul]

/-- The printed water-filling parameter, clamped at one for inactive coordinates. -/
noncomputable def tadWaterParam (b level : ℝ) : ℝ :=
  min 1 (level * (level+1) / bridgeCoupling b ^ 2)

/-- The exact rate assigned to one coordinate by the water level. -/
noncomputable def tadWaterRate (b level : ℝ) : ℝ := (1/2) * Real.log (1 / tadWaterParam b level)

private theorem tadWaterParam_pos {b level : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) :
    0 < tadWaterParam b level := by
  have hk : bridgeCoupling b ≠ 0 := div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁))
  exact lt_min (by norm_num) (by positivity)

private theorem tadWaterParam_le_one (b level : ℝ) : tadWaterParam b level ≤ 1 := min_le_left _ _

theorem tadWaterRate_nonneg {b level : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) :
    0 ≤ tadWaterRate b level := by
  have ht := tadWaterParam_pos hb hb₁ hlevel
  apply mul_nonneg (by norm_num)
  exact Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using tadWaterParam_le_one b level))

theorem exp_neg_two_tadWaterRate {b level : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) :
    Real.exp (-2 * tadWaterRate b level) = tadWaterParam b level := by
  have ht := tadWaterParam_pos hb hb₁ hlevel
  unfold tadWaterRate
  rw [Real.log_div one_ne_zero ht.ne', Real.log_one]
  have he : -2 * ((1/2 : ℝ) * (0 - Real.log (tadWaterParam b level))) =
      Real.log (tadWaterParam b level) := by ring
  rw [he, Real.exp_log ht]

private theorem tadMarginal_le_waterLevel {b level : ℝ}
    (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) :
    tadMarginal b (tadWaterRate b level) ≤ level := by
  let m := tadMarginal b (tadWaterRate b level)
  have hm : 0 ≤ m := tadMarginal_nonneg _ _
  have hk' : bridgeCoupling b ≠ 0 := div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁))
  have hk : 0 < bridgeCoupling b ^ 2 := by positivity
  have hm2 := tadMarginal_identity b (tadWaterRate b level)
  rw [exp_neg_two_tadWaterRate hb hb₁ hlevel] at hm2
  have ht := min_le_right (1 : ℝ) (level*(level+1)/bridgeCoupling b ^ 2)
  have hmul := (le_div_iff₀ hk).mp ht
  change tadWaterParam b level * bridgeCoupling b ^ 2 ≤ _ at hmul
  change m * (m+1) = _ at hm2
  have hineq : m * (m+1) ≤ level*(level+1) := by linarith only [hmul, hm2]
  change m ≤ level
  by_contra! h
  nlinarith only [hineq, mul_pos (sub_pos.mpr h) (show 0 < m+level+1 by linarith)]

private theorem tadMarginal_eq_waterLevel_of_active {b level : ℝ}
    (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) (hactive : 0 < tadWaterRate b level) :
    tadMarginal b (tadWaterRate b level) = level := by
  let m := tadMarginal b (tadWaterRate b level)
  have hm : 0 ≤ m := tadMarginal_nonneg _ _
  have hml := tadMarginal_le_waterLevel hb hb₁ hlevel
  have hk : bridgeCoupling b ^ 2 ≠ 0 := pow_ne_zero 2
    (div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁)))
  have ht : tadWaterParam b level < 1 := by
    rcases (tadWaterParam_le_one b level).lt_or_eq with h | h
    · exact h
    · unfold tadWaterRate at hactive
      simp [h] at hactive
  have he : tadWaterParam b level = level*(level+1)/bridgeCoupling b ^ 2 := by
    unfold tadWaterParam at ht ⊢
    rw [min_lt_iff] at ht
    exact min_eq_right (ht.resolve_left (lt_irrefl 1)).le
  have hm2 := tadMarginal_identity b (tadWaterRate b level)
  rw [exp_neg_two_tadWaterRate hb hb₁ hlevel, he, mul_div_cancel₀ _ hk] at hm2
  change m * (m+1) = level*(level+1) at hm2
  change m ≤ level at hml
  change m = level
  by_contra h
  have hlt : m < level := lt_of_le_of_ne hml h
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < m+level+1 by linarith)]

/-- The printed allocation maximizes the actual scalar objectives summed over
coordinates once its water level meets the rate budget. -/
theorem tadWaterRate_optimal {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i < 1) {level R : ℝ} (hlevel : 0 < level)
    (hR : ∑ i, tadWaterRate (b i) level = R)
    (q : ι → ℝ) (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ R) :
    (∑ i, gaussianHanValue 0 (b i) (Real.exp (-2*q i))) ≤
      ∑ i, gaussianHanValue 0 (b i) (tadWaterParam (b i) level) := by
  have hb₂ (i : ι) : (b i)^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr (hb₁ i)) (show 0 < b i + 1 by linarith [hb i])]
  have hs (i : ι) : gaussianHanValue 0 (b i) (Real.exp (-2*q i)) -
      gaussianHanValue 0 (b i) (tadWaterParam (b i) level) ≤
        level * (q i - tadWaterRate (b i) level) := by
    rw [← exp_neg_two_tadWaterRate (hb i).ne' (hb₂ i) hlevel]
    apply (tad_objective_support (hb i).ne' (hb₂ i) _ _).trans
    rcases (tadWaterRate_nonneg (hb i).ne' (hb₂ i) hlevel).lt_or_eq with h | h
    · rw [tadMarginal_eq_waterLevel_of_active (hb i).ne' (hb₂ i) hlevel h]
    · have hd : 0 ≤ q i - tadWaterRate (b i) level := by rw [← h, sub_zero]; exact hq₀ i
      exact mul_le_mul_of_nonneg_right (tadMarginal_le_waterLevel (hb i).ne' (hb₂ i) hlevel) hd
  have hall := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hs i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hR] at hall
  linarith [mul_nonpos_of_nonneg_of_nonpos hlevel.le (sub_nonpos.mpr hq)]

private theorem tadWaterRate_log {b level : ℝ}
    (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) :
    tadWaterRate b level = -(Real.log (tadWaterParam b level))/2 := by
  unfold tadWaterRate
  rw [Real.log_div one_ne_zero (tadWaterParam_pos hb hb₁ hlevel).ne', Real.log_one]
  ring

private theorem continuousAt_tadWaterRate {b level : ℝ}
    (hb : b ≠ 0) (hb₁ : b^2 < 1) (hlevel : 0 < level) : ContinuousAt (tadWaterRate b) level := by
  have ht : Continuous (tadWaterParam b) :=
    continuous_const.min ((continuous_id.mul (continuous_id.add continuous_const)).div_const _)
  have hdiv : ContinuousAt (fun x => 1 / tadWaterParam b x) level :=
    continuousAt_const.div ht.continuousAt (tadWaterParam_pos hb hb₁ hlevel).ne'
  exact (hdiv.log (div_ne_zero one_ne_zero (tadWaterParam_pos hb hb₁ hlevel).ne')).const_mul _

private theorem tadWaterRate_compare {b lo hi : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) : tadWaterRate b hi ≤ tadWaterRate b lo := by
  have hh : 0 < hi := hlo.trans_le hhi
  have hq : lo*(lo+1) ≤ hi*(hi+1) :=
    mul_le_mul hhi (by linarith) (by linarith) hh.le
  have ht : tadWaterParam b lo ≤ tadWaterParam b hi := min_le_min_left 1
    (div_le_div_of_nonneg_right hq (sq_nonneg _))
  have hhlog := Real.log_le_log (tadWaterParam_pos hb hb₁ hlo) ht
  rw [tadWaterRate_log hb hb₁ hlo, tadWaterRate_log hb hb₁ hh]
  linarith

private theorem tadWaterRate_compare_of_active {b lo hi : ℝ} (hb : b ≠ 0) (hb₁ : b^2 < 1)
    (hlo : 0 < lo) (hhi : lo < hi) (hactive : 0 < tadWaterRate b hi) :
    tadWaterRate b hi < tadWaterRate b lo := by
  have hh : 0 < hi := hlo.trans hhi
  have hk' : bridgeCoupling b ≠ 0 := div_ne_zero hb (sub_ne_zero.mpr (ne_of_gt hb₁))
  have hk : 0 < bridgeCoupling b ^ 2 := by positivity
  have hq : lo*(lo+1) < hi*(hi+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hhi) (show 0 < lo+hi+1 by linarith)]
  have hti : tadWaterParam b hi < 1 := by
    rcases (tadWaterParam_le_one b hi).lt_or_eq with h | h
    · exact h
    · simp [tadWaterRate, h] at hactive
  have hfrac : hi*(hi+1)/bridgeCoupling b^2 < 1 := by
    have hh := hti
    unfold tadWaterParam at hh
    exact (min_lt_iff.mp hh).resolve_left (lt_irrefl 1)
  have ht : tadWaterParam b lo < tadWaterParam b hi := by
    have hd := (div_lt_div_iff_of_pos_right hk).mpr hq
    unfold tadWaterParam
    rw [min_eq_right hfrac.le, min_eq_right (hd.trans hfrac).le]
    exact hd
  have hhlog := Real.log_lt_log (tadWaterParam_pos hb hb₁ hlo) ht
  rw [tadWaterRate_log hb hb₁ hlo, tadWaterRate_log hb hb₁ hh]
  linarith

private theorem sq_lt_one_of_pos_lt_one {b : ℝ} (h : 0 < b) (hb : b < 1) : b^2 < 1 := by
  nlinarith only [mul_pos (sub_pos.mpr hb) (show 0 < b+1 by linarith)]

/-- For nonzero canonical correlations and positive total rate, the paper's
water-level equation has exactly one positive root. -/
theorem existsUnique_tadWaterLevel {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i < 1) {R : ℝ} (hR : 0 < R) :
    ∃! level : ℝ, 0 < level ∧ ∑ i, tadWaterRate (b i) level = R := by
  classical
  have hb₂ (i : ι) : (b i)^2 < 1 := sq_lt_one_of_pos_lt_one (hb i) (hb₁ i)
  let i₀ : ι := Classical.choice inferInstance
  let lo := tadMarginal (b i₀) R
  let hi := 1 + ∑ i, bridgeCoupling (b i)^2
  let f (level : ℝ) := ∑ i, tadWaterRate (b i) level
  have hlo : 0 < lo := tadMarginal_pos (hb i₀).ne' (hb₂ i₀) R
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hk (i : ι) : 0 < bridgeCoupling (b i)^2 := by
    have h := div_ne_zero (hb i).ne' (sub_ne_zero.mpr (ne_of_gt (hb₂ i)))
    change bridgeCoupling (b i) ≠ 0 at h
    positivity
  have hsum (i : ι) : bridgeCoupling (b i)^2 ≤ ∑ j, bridgeCoupling (b j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (bridgeCoupling (b j))) (Finset.mem_univ i)
  have hiexp : Real.exp (-2*R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hid : lo*(lo+1) = bridgeCoupling (b i₀)^2*Real.exp (-2*R) := tadMarginal_identity _ _
  have hlohi : lo ≤ hi := by
    have hmul := mul_le_mul_of_nonneg_left hiexp (hk i₀).le
    dsimp [hi]
    nlinarith [sq_nonneg lo, hsum i₀]
  have hr₀ : tadWaterRate (b i₀) lo = R := by
    rw [tadWaterRate_log (hb i₀).ne' (hb₂ i₀) hlo, tadWaterParam, hid,
      mul_div_cancel_left₀ _ (hk i₀).ne', min_eq_right hiexp, Real.log_exp]
    ring
  have hflo : R ≤ f lo := by
    rw [← hr₀]
    exact Finset.single_le_sum
      (fun i _ => tadWaterRate_nonneg (hb i).ne' (hb₂ i) hlo) (Finset.mem_univ i₀)
  have hfhi : f hi = 0 := by
    unfold f
    apply Finset.sum_eq_zero
    intro i _
    have hnum : bridgeCoupling (b i)^2 ≤ hi*(hi+1) := by
      have hx := hsum i
      have hxh : bridgeCoupling (b i)^2 ≤ hi := by dsimp [hi]; linarith
      nlinarith [sq_nonneg hi]
    have hd : 1 ≤ hi*(hi+1)/bridgeCoupling (b i)^2 :=
      (le_div_iff₀ (hk i)).mpr (by simpa using hnum)
    simp [tadWaterRate, tadWaterParam, min_eq_left hd]
  have hc : ContinuousOn f (Set.Icc lo hi) := by
    unfold f
    exact continuousOn_finsetSum _ fun i _ x hx =>
      (continuousAt_tadWaterRate (hb i).ne' (hb₂ i) (hlo.trans_le hx.1)).continuousWithinAt
  obtain ⟨a, ha, har⟩ := intermediate_value_Icc' hlohi hc
    (show R ∈ Set.Icc (f hi) (f lo) from ⟨hfhi.trans_le hR.le, hflo⟩)
  have ha₀ : 0 < a := hlo.trans_le ha.1
  refine ⟨a, ⟨ha₀, har⟩, ?_⟩
  intro y hy
  have hstrict (x z : ℝ) (hx : 0 < x) (hxz : x < z) (hz : f z = R) : f z < f x := by
    have hpos : ∃ i, 0 < tadWaterRate (b i) z := by
      by_contra! hn
      have hle : f z ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
      linarith
    obtain ⟨i, hi⟩ := hpos
    exact Finset.sum_lt_sum
      (fun j _ => tadWaterRate_compare (hb j).ne' (hb₂ j) hx hxz.le)
      ⟨i, Finset.mem_univ _, tadWaterRate_compare_of_active (hb i).ne' (hb₂ i) hx hxz hi⟩
  rcases lt_trichotomy y a with h | rfl | h
  · have hs := hstrict y a hy.1 h har
    have hy' : f y = R := hy.2
    linarith
  · rfl
  · have hy' : f y = R := hy.2
    have hs := hstrict a y ha₀ h hy'
    linarith

/-- The exact variational equality in the Gaussian TAD water-filling theorem:
the maximum over nonnegative rates with budget R is the printed sum at the
unique positive water level. -/
theorem gaussianTad_waterFilling {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i < 1) {R : ℝ} (hR : 0 < R) :
    ∃! level : ℝ, (0 < level ∧ ∑ i, tadWaterRate (b i) level = R) ∧
      IsGreatest {v : ℝ | ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) ≤ R ∧
        v = ∑ i, gaussianHanValue 0 (b i) (Real.exp (-2*q i))}
        (∑ i, gaussianHanValue 0 (b i) (tadWaterParam (b i) level)) := by
  obtain ⟨level, ⟨hlevel, hbudget⟩, hu⟩ := existsUnique_tadWaterLevel b hb hb₁ hR
  have hb₂ (i : ι) : (b i)^2 < 1 := sq_lt_one_of_pos_lt_one (hb i) (hb₁ i)
  refine ⟨level, ⟨⟨hlevel, hbudget⟩, ?_⟩, fun y hy => hu y hy.1⟩
  refine ⟨⟨fun i => tadWaterRate (b i) level,
    fun i => tadWaterRate_nonneg (hb i).ne' (hb₂ i) hlevel, hbudget.le, ?_⟩, ?_⟩
  · exact Finset.sum_congr rfl fun i _ => by rw [exp_neg_two_tadWaterRate (hb i).ne' (hb₂ i) hlevel]
  · rintro _ ⟨q, hq₀, hq, rfl⟩
    exact tadWaterRate_optimal b hb hb₁ hlevel hbudget q hq₀ hq

open Lean in
run_cmd do
  for result in #[``bridgeVariance, ``bridgeCoupling, ``bridgeCovariance, ``gaussianHanValue,
      ``tadMarginal, ``tadMarginal_identity, ``gaussianHanValue_tad_eq,
      ``hasDerivAt_gaussianHanValue_tad, ``tadMarginal_strictAnti,
      ``tadWaterParam, ``tadWaterRate, ``tadWaterRate_nonneg,
      ``exp_neg_two_tadWaterRate, ``tadWaterRate_optimal,
      ``existsUnique_tadWaterLevel, ``gaussianTad_waterFilling] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
