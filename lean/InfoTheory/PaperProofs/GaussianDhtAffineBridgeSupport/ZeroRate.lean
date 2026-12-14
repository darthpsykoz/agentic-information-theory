import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.WaterFilling
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The exact zero-rate limits of the manuscript's three scalar parametrizations. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The printed scalar Gaussian conditional-rate functional, in nats. -/
noncomputable def gaussianConditionalRate (a t : ℝ) : ℝ :=
  Real.log (bridgeVariance a t / t) / 2

/-- The printed scalar Gaussian unbinned rate, in nats. -/
noncomputable def gaussianUnbinnedRate (t : ℝ) : ℝ := Real.log (1/t) / 2

private theorem bridge_sqrt_one {b : ℝ} (hb : b^2 < 1) :
    Real.sqrt (1 + 4 * bridgeCoupling b ^ 2) = (1+b^2)/(1-b^2) := by
  have hd : 0 < 1-b^2 := sub_pos.mpr hb
  have hn : 0 ≤ (1+b^2)/(1-b^2) := by positivity
  rw [← Real.sqrt_sq hn]
  congr 1
  unfold bridgeCoupling
  field_simp
  ring

theorem bridgeCovariance_one (a : ℝ) {b : ℝ} (hb : b^2 < 1) :
    bridgeCovariance a b 1 = b := by
  have hv : bridgeVariance a 1 = 1 := by unfold bridgeVariance; ring
  unfold bridgeCovariance
  simp only [hv, mul_one, bridge_sqrt_one hb]
  have hd : 0 < 1-b^2 := sub_pos.mpr hb
  unfold bridgeCoupling
  have he : 1 + (1+b^2)/(1-b^2) = 2/(1-b^2) := by field_simp; ring
  rw [he]
  field_simp <;> ring

theorem gaussianHanValue_one (a : ℝ) {b : ℝ} (hb : b^2 < 1) :
    gaussianHanValue a b 1 = 0 := by
  have hd : 1-b^2 ≠ 0 := (sub_pos.mpr hb).ne'
  have hv : bridgeVariance a 1 = 1 := by unfold bridgeVariance; ring
  simp [gaussianHanValue, bridgeCovariance_one a hb, hv, hd]

theorem gaussianConditionalRate_one (a : ℝ) : gaussianConditionalRate a 1 = 0 := by
  have hv : bridgeVariance a 1 = 1 := by unfold bridgeVariance; ring
  simp [gaussianConditionalRate, hv]

theorem gaussianUnbinnedRate_one : gaussianUnbinnedRate 1 = 0 := by simp [gaussianUnbinnedRate]

private theorem hasDerivAt_bridgeVariance_one (a : ℝ) :
    HasDerivAt (bridgeVariance a) (a^2) 1 := by
  convert (((hasDerivAt_id (1 : ℝ)).const_mul (a^2)).const_add (1-a^2)) using 1
  · rfl
  · simp only [mul_one]

theorem hasDerivAt_gaussianHanValue_one (a : ℝ) {b : ℝ} (hb : b^2 < 1) :
    HasDerivAt (gaussianHanValue a b) (-(a-b)^2 / (2*(1-b^2))) 1 := by
  let z := bridgeCoupling b
  let w := bridgeVariance a
  let u := bridgeCovariance a b
  have hw : HasDerivAt w (a^2) 1 := hasDerivAt_bridgeVariance_one a
  have hw₁ : w 1 = 1 := by unfold w bridgeVariance; ring
  have hu₁ : u 1 = b := bridgeCovariance_one a hb
  have hd0 : 0 < 1-b^2 := sub_pos.mpr hb
  have hg : HasDerivAt (fun t : ℝ => t*w t) (1+a^2) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).mul hw) using 1
    · rfl
    · simp only [id_eq, hw₁, one_mul, mul_one]
  have harg : HasDerivAt (fun t : ℝ => 1+4*z^2*t*w t) (4*z^2*(1+a^2)) 1 := by
    convert (hg.const_mul (4*z^2)).const_add 1 using 1
    funext t
    ring
  have harg₁ : 0 < 1+4*z^2*(1 : ℝ)*w 1 := by rw [hw₁]; positivity
  have hs := (harg.sqrt harg₁.ne').const_add 1
  have hsn : 1 + Real.sqrt (1+4*z^2*(1 : ℝ)*w 1) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => 2*z*t*w t) (2*z*(1+a^2)) 1 := by
    convert hg.const_mul (2*z) using 1
    funext t
    ring
  have hud : DifferentiableAt ℝ u 1 := (hnum.div hs hsn).differentiableAt
  let u' := deriv u 1
  have hu : HasDerivAt u u' 1 := hud.hasDerivAt
  let d (t : ℝ) := t*w t - u t^2
  have hd₁ : d 1 = 1-b^2 := by simp [d, hw₁, hu₁]
  have hd : HasDerivAt d (1+a^2-2*b*u') 1 := by
    convert hg.sub (hu.pow 2) using 1
    simp only [hu₁, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
  have hN : HasDerivAt (fun t : ℝ => t*(1-b^2)) (1-b^2) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (1-b^2)
  have hfrac := hN.div hd (hd₁.symm ▸ hd0.ne')
  have hl := (hfrac.log (by simpa [hd₁, hd0.ne'])).const_mul (1/2)
  have he : HasDerivAt (fun t : ℝ => z*(b - a*(1-t)-u t)) (z*(a-u')) 1 := by
    have hi := ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul a
    simpa using (((hi.const_sub b).sub hu).const_mul z)
  convert he.add hl using 1
  · rfl
  · change -(a-b)^2 / (2*(1-b^2)) = z*(a-u') + (1/2) *
      (((1-b^2)*d 1 - (1*(1-b^2))*(1+a^2-2*b*u')) / (d 1)^2 /
        ((1 : ℝ)*(1-b^2)/d 1))
    simp only [hd₁, one_mul, div_self hd0.ne', div_one]
    unfold z bridgeCoupling
    field_simp [hd0.ne'] <;> ring

theorem hasDerivAt_gaussianConditionalRate_one (a : ℝ) :
    HasDerivAt (gaussianConditionalRate a) (-(1-a^2)/2) 1 := by
  have hw₁ : bridgeVariance a 1 = 1 := by unfold bridgeVariance; ring
  have hw := hasDerivAt_bridgeVariance_one a
  have hratio := hw.div (hasDerivAt_id (1 : ℝ)) one_ne_zero
  have hlog := (hratio.log (by simp [hw₁])).div_const 2
  convert hlog using 1
  · rfl
  · change -(1-a^2)/2 = ((a^2*1 - bridgeVariance a 1*1)/(1 : ℝ)^2) /
      (bridgeVariance a 1 / 1) / 2
    rw [hw₁]
    ring

theorem hasDerivAt_gaussianUnbinnedRate_one : HasDerivAt gaussianUnbinnedRate (-(1/2)) 1 := by
  have hf := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div (hasDerivAt_id (1 : ℝ)) one_ne_zero
  convert (hf.log (by norm_num)).div_const 2 using 1
  · rfl
  · change -(1/2 : ℝ) = ((0*1-1*1)/(1 : ℝ)^2) / (1/1) / 2
    norm_num

private theorem tendsto_ratio_left_of_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 1) (hg : HasDerivAt g b 1)
    (hf₀ : f 1 = 0) (hg₀ : g 1 = 0) (hb : b ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[<] (1 : ℝ)) (𝓝 (a/b)) := by
  have ht := (hf.tendsto_slope.div hg.tendsto_slope hb).mono_left (nhdsLT_le_nhdsNE _)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change slope f 1 t / slope g 1 t = _
  rw [slope_def_field, slope_def_field, hf₀, hg₀, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr (ne_of_lt (show t < 1 from ht))) _ _]

/-- The three exact analytic ratios underlying the operational zero-rate slopes. -/
theorem bridge_zeroRate_ratios (a b : ℝ) (ha : a^2 < 1) (hb : b^2 < 1) :
    Tendsto (fun t => gaussianHanValue a b t / gaussianUnbinnedRate t)
      (𝓝[<] (1 : ℝ)) (𝓝 ((a-b)^2 / (1-b^2))) ∧
    Tendsto (fun t => gaussianHanValue a b t / (gaussianConditionalRate a t + gaussianHanValue a b t))
      (𝓝[<] (1 : ℝ)) (𝓝 (((a-b)/(1-a*b))^2)) ∧
    Tendsto (fun t => gaussianHanValue a b t / gaussianConditionalRate a t)
      (𝓝[<] (1 : ℝ)) (𝓝 ((a-b)^2 / ((1-a^2)*(1-b^2)))) := by
  have hH := hasDerivAt_gaussianHanValue_one a hb
  have hC := hasDerivAt_gaussianConditionalRate_one a
  have hH₀ := gaussianHanValue_one a hb
  have hC₀ := gaussianConditionalRate_one a
  have ha₀ : 0 < 1-a^2 := sub_pos.mpr ha
  have hb₀ : 0 < 1-b^2 := sub_pos.mpr hb
  have hp : (-(1-a^2)/2) + (-(a-b)^2/(2*(1-b^2))) < 0 :=
    add_neg_of_neg_of_nonpos (by linarith only [ha₀])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hab : 1-a*b ≠ 0 := by
    intro h
    have hsym : (1-a^2)*(1-b^2) + (a-b)^2 = (1-a*b)^2 := by ring
    rw [h] at hsym
    nlinarith [mul_pos ha₀ hb₀, sq_nonneg (a-b)]
  refine ⟨?_, ?_, ?_⟩
  · convert tendsto_ratio_left_of_zero hH hasDerivAt_gaussianUnbinnedRate_one hH₀
      gaussianUnbinnedRate_one (by norm_num) using 2
    field_simp <;> ring
  · convert tendsto_ratio_left_of_zero hH (hC.add hH) hH₀ (by simp [hH₀, hC₀]) hp.ne using 2
    have heq : -(1-a^2)/2 + -(a-b)^2/(2*(1-b^2)) = -(1-a*b)^2/(2*(1-b^2)) := by
      field_simp [hb₀.ne'] <;> ring
    rw [heq]
    field_simp [hb₀.ne', hab] <;> ring
  · convert tendsto_ratio_left_of_zero hH hC hH₀ hC₀
        (show -(1-a^2)/2 ≠ 0 by linarith only [ha₀]) using 2
    field_simp <;> ring

open Lean in
run_cmd do
  for result in #[``gaussianConditionalRate, ``gaussianUnbinnedRate, ``bridgeCovariance_one,
      ``gaussianHanValue_one, ``gaussianConditionalRate_one, ``gaussianUnbinnedRate_one,
      ``hasDerivAt_gaussianHanValue_one, ``hasDerivAt_gaussianConditionalRate_one,
      ``hasDerivAt_gaussianUnbinnedRate_one, ``bridge_zeroRate_ratios] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
