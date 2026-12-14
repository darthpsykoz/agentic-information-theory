import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ZeroRate

/-! The scalar covariance stationarity identity and the exact anti-diagonal law. -/

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

theorem bridgeVariance_pos {a t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    0 < bridgeVariance a t := by
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr ha) (mul_nonneg (sq_nonneg _) ht.le)

/-- The actual scalar covariance optimizes the Gaussian functional at the
stationary point from the manuscript. -/
theorem bridgeCovariance_stationary {a b t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    bridgeCovariance a b t = bridgeCoupling b *
      (t * bridgeVariance a t - bridgeCovariance a b t ^ 2) := by
  let K := bridgeCoupling b
  let A := t * bridgeVariance a t
  let s := Real.sqrt (1 + 4*K^2*A)
  have hA : 0 < A := mul_pos ht (bridgeVariance_pos ha ht)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1 + 4*K^2*A := Real.sq_sqrt (by positivity)
  have hs₁ : 0 < 1+s := by linarith
  have hu : bridgeCovariance a b t = 2*K*A/(1+s) := by
    unfold bridgeCovariance
    change 2*K*t*bridgeVariance a t / (1+Real.sqrt (1+4*K^2*t*bridgeVariance a t)) = _
    simp only [s,A]
    rw [mul_assoc (4*K^2), mul_assoc (2*K)]
  rw [hu]
  change 2*K*A/(1+s) = K*(A-(2*K*A/(1+s))^2)
  field_simp [hs₁.ne']
  linear_combination -K*hs2

private theorem bridge_antidiagonal_sqrt {a t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    Real.sqrt (1 + 4 * bridgeCoupling (-a)^2 * t * bridgeVariance a t) =
      1 + 2*a^2*t/(1-a^2) := by
  have hδ : 0 < 1-a^2 := sub_pos.mpr ha
  have hr : 0 ≤ 1 + 2*a^2*t/(1-a^2) := by positivity
  rw [← Real.sqrt_sq hr]
  congr 1
  unfold bridgeCoupling bridgeVariance
  simp only [neg_sq]
  field_simp [hδ.ne']
  <;> ring

/-- The scalar optimizing covariance on the anti-correlated diagonal. -/
theorem bridgeCovariance_antidiagonal {a t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    bridgeCovariance a (-a) t = -a*t := by
  have hw := bridgeVariance_pos ha ht
  have hd : 0 < 1-a^2 := sub_pos.mpr ha
  have hiden : 1 + (1+2*a^2*t/(1-a^2)) = 2*bridgeVariance a t/(1-a^2) := by
    unfold bridgeVariance
    field_simp [hd.ne'] <;> ring
  unfold bridgeCovariance
  rw [bridge_antidiagonal_sqrt ha ht, hiden]
  unfold bridgeCoupling
  simp only [neg_sq]
  field_simp [hd.ne', hw.ne'] <;> ring

/-- The exact anti-diagonal scalar Han law in Theorem 2. -/
theorem gaussianHanValue_antidiagonal {a t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    gaussianHanValue a (-a) t = (2*a^2/(1-a^2))*(1-t) := by
  have hd : 0 < 1-a^2 := sub_pos.mpr ha
  have hdet : t*bridgeVariance a t - (-a*t)^2 = t*(1-a^2) := by
    unfold bridgeVariance
    ring
  rw [gaussianHanValue, bridgeCovariance_antidiagonal ha ht, hdet, neg_sq,
    div_self (mul_ne_zero ht.ne' hd.ne'), Real.log_one, mul_zero, add_zero]
  unfold bridgeCoupling
  simp only [neg_sq]
  field_simp [hd.ne'] <;> ring

/-- The covariance determinant is strictly positive for the whole positive
parameter range used by the Gaussian Han functional. -/
theorem bridgeDeterminant_pos {a b t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    0 < t * bridgeVariance a t - bridgeCovariance a b t^2 := by
  let K := bridgeCoupling b
  let u := bridgeCovariance a b t
  let d := t * bridgeVariance a t - u^2
  have hu : u = K*d := bridgeCovariance_stationary ha ht
  have hKu : 0 ≤ K*u := by
    have hw := bridgeVariance_pos ha ht
    have harg : 0 ≤ 1+4*K^2*t*bridgeVariance a t := by positivity
    have hn : 0 ≤ Real.sqrt (1+4*K^2*t*bridgeVariance a t) := Real.sqrt_nonneg _
    change 0 ≤ K * (2*K*t*bridgeVariance a t /
      (1+Real.sqrt (1+4*K^2*t*bridgeVariance a t)))
    rw [← mul_div_assoc]
    have hm : K*(2*K*t*bridgeVariance a t) = 2*K^2*t*bridgeVariance a t := by ring
    rw [hm]
    positivity
  have hd : d*(1+K*u) = t*bridgeVariance a t := by
    have hp := congrArg (fun x => x*u) hu
    dsimp only [d] at ⊢ hp
    linear_combination -hp
  change 0 < d
  have hdiv := (eq_div_iff (show 1+K*u ≠ 0 by linarith)).mpr hd
  rw [hdiv]
  exact div_pos (mul_pos ht (bridgeVariance_pos ha ht)) (by linarith)

/-- The exact Gaussian Han derivative, with the derivative of the optimizing
covariance canceling by stationarity. -/
theorem hasDerivAt_gaussianHanValue {a b t : ℝ} (ha : a^2 < 1) (hb : b^2 < 1) (ht : 0 < t) :
    HasDerivAt (gaussianHanValue a b)
      (-(bridgeCovariance a b t-a*t)^2 / (2*t*(t*bridgeVariance a t-bridgeCovariance a b t^2))) t := by
  let K := bridgeCoupling b
  let w := bridgeVariance a
  let u := bridgeCovariance a b
  let d (x : ℝ) := x*w x - u x^2
  have hpos := bridgeDeterminant_pos (b := b) ha ht
  have hd₀ : 0 < d t := hpos
  have hw₀ : 0 < w t := bridgeVariance_pos ha ht
  have hb₀ : 0 < 1-b^2 := sub_pos.mpr hb
  have hw : HasDerivAt w (a^2) t := by
    convert (((hasDerivAt_id t).const_mul (a^2)).const_add (1-a^2)) using 1
    · rfl
    · simp only [mul_one]
  have hg : HasDerivAt (fun x : ℝ => x*w x) (w t+t*a^2) t := by
    convert ((hasDerivAt_id t).mul hw) using 1
    · rfl
    · simp only [id_eq, one_mul]
  have harg : HasDerivAt (fun x : ℝ => 1+4*K^2*x*w x) (4*K^2*(w t+t*a^2)) t := by
    convert (hg.const_mul (4*K^2)).const_add 1 using 1
    funext x
    ring
  have hs := (harg.sqrt (by positivity)).const_add 1
  have hsn : 1 + Real.sqrt (1+4*K^2*t*w t) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2*K*x*w x) (2*K*(w t+t*a^2)) t := by
    convert hg.const_mul (2*K) using 1
    funext x
    ring
  have hud : DifferentiableAt ℝ u t := (hnum.div hs hsn).differentiableAt
  let u' := deriv u t
  have hu : HasDerivAt u u' t := hud.hasDerivAt
  have hd : HasDerivAt d (w t+t*a^2-2*u t*u') t := by
    convert hg.sub (hu.pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
  have hN : HasDerivAt (fun x : ℝ => x*(1-b^2)) (1-b^2) t := by
    simpa using (hasDerivAt_id t).mul_const (1-b^2)
  have hfrac := hN.div hd hd₀.ne'
  have hl := (hfrac.log (by exact div_ne_zero (mul_ne_zero ht.ne' hb₀.ne') hd₀.ne')).const_mul (1/2)
  have he : HasDerivAt (fun x : ℝ => K*(b - a*(1-x)-u x)) (K*(a-u')) t := by
    have hi := ((hasDerivAt_id t).const_sub 1).const_mul a
    simpa using (((hi.const_sub b).sub hu).const_mul K)
  have hstat : K*d t = u t := (bridgeCovariance_stationary ha ht).symm
  have hdet : d t = t*w t-u t^2 := rfl
  convert he.add hl using 1
  · rfl
  · change -(u t-a*t)^2/(2*t*d t) =
      K*(a-u') + (1/2)*(((1-b^2)*d t - (t*(1-b^2))*(w t+t*a^2-2*u t*u')) /
        (d t)^2 / (t*(1-b^2)/d t))
    have hK : K = u t/d t := (eq_div_iff hd₀.ne').mpr hstat
    rw [hK]
    field_simp [ht.ne', hd₀.ne', hb₀.ne']
    linear_combination -(1-b^2)*hdet

private theorem bridgeCovariance_ne_linear {a b t : ℝ} (ha : a^2 < 1) (hb : b^2 < 1)
    (hab : a ≠ b) (ht : 0 < t) : bridgeCovariance a b t ≠ a*t := by
  have hb₀ : 0 < 1-b^2 := sub_pos.mpr hb
  intro h
  have hstat := bridgeCovariance_stationary (b := b) ha ht
  rw [h, bridgeCoupling, bridgeVariance] at hstat
  have hs : a*(1-b^2) = b*(1-a^2) := by
    field_simp [hb₀.ne'] at hstat
    linear_combination hstat
  have hprod : (a-b)*(1+a*b) = 0 := by
    linear_combination hs
  have hnon : 1+a*b ≠ 0 := by
    intro h
    have he : (1-a^2)*(1-b^2)+(a+b)^2 = (1+a*b)^2 := by ring
    rw [h] at he
    nlinarith [mul_pos (sub_pos.mpr ha) hb₀, sq_nonneg (a+b)]
  exact hab (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnon))

/-- Strict decrease of the scalar Han functional on the whole positive domain. -/
theorem gaussianHanValue_strictAntiOn {a b : ℝ} (ha : a^2 < 1) (hb : b^2 < 1) (hab : a ≠ b) :
    StrictAntiOn (gaussianHanValue a b) (Set.Ioi 0) := by
  intro x hx y hy hxy
  let f := gaussianHanValue a b
  let f' (t : ℝ) := -(bridgeCovariance a b t-a*t)^2 /
    (2*t*(t*bridgeVariance a t-bridgeCovariance a b t^2))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (f' t) t :=
    hasDerivAt_gaussianHanValue ha hb ht
  have hc : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f f' hxy hc
    (fun t ht => hd t (hx.trans ht.1))
  have ht₀ : 0 < t := hx.trans ht.1
  have hne := sub_ne_zero.mpr (bridgeCovariance_ne_linear ha hb hab ht₀)
  have hp := bridgeDeterminant_pos (b := b) ha ht₀
  have hf' : f' t < 0 := by
    dsimp only [f']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  rw [h] at hf'
  have hn := mul_neg_of_neg_of_pos hf' (sub_pos.mpr hxy)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at hn
  exact sub_neg.mp hn

/-- The exact conditional-rate derivative on positive parameters. -/
theorem hasDerivAt_gaussianConditionalRate {a t : ℝ} (ha : a^2 < 1) (ht : 0 < t) :
    HasDerivAt (gaussianConditionalRate a) (-(1-a^2)/(2*t*bridgeVariance a t)) t := by
  have hwpos := bridgeVariance_pos ha ht
  have hw : HasDerivAt (bridgeVariance a) (a^2) t := by
    convert (((hasDerivAt_id t).const_mul (a^2)).const_add (1-a^2)) using 1
    · rfl
    · simp only [mul_one]
  have hlog := ((hw.div (hasDerivAt_id t) ht.ne').log
    (div_ne_zero hwpos.ne' ht.ne')).div_const 2
  convert hlog using 1
  · rfl
  · change -(1-a^2)/(2*t*bridgeVariance a t) =
      ((a^2*t-bridgeVariance a t*1)/t^2)/(bridgeVariance a t/t)/2
    field_simp [ht.ne', hwpos.ne']
    unfold bridgeVariance
    ring

theorem gaussianConditionalRate_strictAntiOn {a : ℝ} (ha : a^2 < 1) :
    StrictAntiOn (gaussianConditionalRate a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  let f := gaussianConditionalRate a
  let f' (t : ℝ) := -(1-a^2)/(2*t*bridgeVariance a t)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (f' t) t :=
    hasDerivAt_gaussianConditionalRate ha ht
  have hc : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f f' hxy hc
    (fun t ht => hd t (hx.trans ht.1))
  have ht₀ : 0 < t := hx.trans ht.1
  have hw := bridgeVariance_pos ha ht₀
  have hf' : f' t < 0 := by
    dsimp only [f']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ha)) (by positivity)
  rw [h] at hf'
  have hn := mul_neg_of_neg_of_pos hf' (sub_pos.mpr hxy)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at hn
  exact sub_neg.mp hn

/-- The printed conditional-rate parametrization and its binned counterpart
each attain every positive rate at exactly one parameter in the open unit interval. -/
theorem gaussian_scalar_rate_parameter {a b r : ℝ} (ha : a^2 < 1) (hb : b^2 < 1)
    (hab : a ≠ b) (hr : 0 < r) (binned : Bool) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧
      gaussianConditionalRate a t + (if binned then gaussianHanValue a b t else 0) = r := by
  let f (t : ℝ) := gaussianConditionalRate a t + (if binned then gaussianHanValue a b t else 0)
  have hf₁ : f 1 = 0 := by simp [f, gaussianConditionalRate_one, gaussianHanValue_one a hb]
  have hantiH := gaussianHanValue_strictAntiOn ha hb hab
  have hantiC := gaussianConditionalRate_strictAntiOn ha
  have hanti : StrictAntiOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hC := hantiC hx hy hxy
    have hH := hantiH hx hy hxy
    cases binned <;> simp [f] <;> linarith
  let t₀ := (1-a^2)*Real.exp (-2*(r+1))
  have ha₀ : 0 < 1-a^2 := sub_pos.mpr ha
  have ht₀ : 0 < t₀ := mul_pos ha₀ (Real.exp_pos _)
  have ht₁ : t₀ < 1 := by
    have he : Real.exp (-2*(r+1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc
      t₀ ≤ Real.exp (-2*(r+1)) := by
        dsimp [t₀]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1-a^2 ≤ 1 by linarith [sq_nonneg a]) (Real.exp_pos _).le
      _ < _ := he
  have hlo : r+1 ≤ gaussianConditionalRate a t₀ := by
    have hw : 1-a^2 ≤ bridgeVariance a t₀ :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht₀.le)
    have hcancel : (1-a^2)/t₀ = Real.exp (2*(r+1)) := by
      dsimp [t₀]
      calc
        _ = (Real.exp (-2*(r+1)))⁻¹ := by field_simp [ha₀.ne'] <;> ring
        _ = _ := by rw [← Real.exp_neg]; congr 1; ring
    have hratio := div_le_div_of_nonneg_right hw ht₀.le
    rw [hcancel] at hratio
    have hlog := Real.log_le_log (Real.exp_pos _) hratio
    rw [Real.log_exp] at hlog
    unfold gaussianConditionalRate
    linarith
  have hHlo : 0 ≤ gaussianHanValue a b t₀ := by
    have h := hantiH (show t₀ ∈ Set.Ioi (0 : ℝ) from ht₀)
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) ht₁
    rw [gaussianHanValue_one a hb] at h
    exact h.le
  have hlow : r < f t₀ := by cases binned <;> simp [f] <;> linarith
  have hcont : ContinuousOn f (Set.Icc t₀ 1) := by
    intro x hx
    have hx₀ : 0 < x := ht₀.trans_le hx.1
    have hC := (hasDerivAt_gaussianConditionalRate ha hx₀).continuousAt
    have hH := (hasDerivAt_gaussianHanValue ha hb hx₀).continuousAt
    cases binned
    · simpa [f] using hC.continuousWithinAt
    · simp only [f, ite_true]
      convert (hC.add hH).continuousWithinAt using 1
  obtain ⟨t, ht, hr'⟩ := intermediate_value_Icc' ht₁.le hcont
    (show r ∈ Set.Icc (f 1) (f t₀) from ⟨hf₁.trans_le hr.le, hlow.le⟩)
  have ht₀' : 0 < t := ht₀.trans_le ht.1
  have ht₁' : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    rw [he, hf₁] at hr'
    linarith)
  refine ⟨t, ⟨⟨ht₀', ht₁'⟩, hr'⟩, ?_⟩
  intro z hz
  rcases lt_trichotomy z t with h | rfl | h
  · have h' := hanti hz.1.1 ht₀' h
    have hz' : f z = r := hz.2
    linarith
  · rfl
  · have h' := hanti ht₀' hz.1.1 h
    have hz' : f z = r := hz.2
    linarith

open Lean in
run_cmd do
  for result in #[``bridgeVariance_pos, ``bridgeCovariance_stationary,
      ``bridgeCovariance_antidiagonal, ``gaussianHanValue_antidiagonal,
      ``bridgeDeterminant_pos, ``hasDerivAt_gaussianHanValue, ``gaussianHanValue_strictAntiOn,
      ``hasDerivAt_gaussianConditionalRate, ``gaussianConditionalRate_strictAntiOn,
      ``gaussian_scalar_rate_parameter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
