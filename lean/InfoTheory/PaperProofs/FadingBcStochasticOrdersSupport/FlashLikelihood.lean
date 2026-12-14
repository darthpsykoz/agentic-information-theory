import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Log-likelihood estimates for the sparse binary flash input. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The half-variance real normal coordinate of a unit circular Gaussian. -/
noncomputable abbrev halfNormal : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)

private theorem halfNormal_pdf (z : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) z = (Real.sqrt Real.pi)⁻¹ * Real.exp (-z^2) := by
  rw [gaussianPDFReal_def]
  norm_num
  field_simp

set_option maxHeartbeats 900000 in
/-- The exact absolute first moment of the normal variable appearing in
the rare-symbol likelihood expansion. -/
theorem halfNormal_abs_mean : (∫ z, |z| ∂halfNormal) = (Real.sqrt Real.pi)⁻¹ := by
  have hone : (∫ z in Ioi (0 : ℝ), z * Real.exp (-z^2)) = 1 / 2 := by
    simpa [Real.rpow_natCast, Real.Gamma_one] using
      (integral_rpow_mul_exp_neg_mul_rpow
        (p := 2) (q := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num))
  have hwhole : (∫ z : ℝ, |z| * Real.exp (-z^2)) = 1 := by
    calc
      _ = ∫ z : ℝ, |z| * Real.exp (-|z|^2) := by simp [sq_abs]
      _ = 2 * ∫ z in Ioi (0 : ℝ), z * Real.exp (-z^2) :=
        integral_comp_abs (f := fun z : ℝ => z * Real.exp (-z^2))
      _ = _ := by rw [hone]; norm_num
  unfold halfNormal
  rw [integral_gaussianReal_eq_integral_smul (f := fun z : ℝ => |z|) (by norm_num)]
  calc
    _ = ∫ z : ℝ, (Real.sqrt Real.pi)⁻¹ * (|z| * Real.exp (-z^2)) := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change gaussianPDFReal 0 (1/2 : ℝ≥0) z • |z| =
          (Real.sqrt Real.pi)⁻¹ * (|z| * Real.exp (-z^2))
        rw [halfNormal_pdf, smul_eq_mul]
        ring
    _ = _ := by rw [integral_const_mul, hwhole, mul_one]

/-- The pointwise bounded-error approximation of the binary mixture
log-likelihood by the clipped signal likelihood. -/
theorem flash_logMixture_clipped (ε z : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    |Real.log (1 - ε + Real.exp z) - max z 0| ≤ Real.log 2 := by
  let p := max z 0
  let d := 1 - ε + Real.exp z
  have hd : 0 < d := by dsimp [d]; linarith [Real.exp_pos z]
  have hu : d ≤ 2 * Real.exp p := by
    dsimp [d]
    have h₁ : Real.exp 0 ≤ Real.exp p := Real.exp_le_exp.mpr (le_max_right _ _)
    have h₂ : Real.exp z ≤ Real.exp p := Real.exp_le_exp.mpr (le_max_left _ _)
    rw [Real.exp_zero] at h₁
    linarith
  have hl : (1 / 2 : ℝ) * Real.exp p ≤ d := by
    rcases le_or_gt 0 z with hz | hz
    · dsimp [p, d]
      rw [max_eq_left hz]
      linarith [Real.exp_nonneg z]
    · dsimp [p, d]
      rw [max_eq_right hz.le, Real.exp_zero]
      linarith [Real.exp_nonneg z]
  have hlogu := Real.log_le_log hd hu
  have hlogl := Real.log_le_log (by positivity : (0 : ℝ) < 1 / 2 * Real.exp p) hl
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlogu hlogl
  rw [one_div (2 : ℝ), Real.log_inv] at hlogl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem flash_rareLogRatio_clipped (ε Λ b : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    |(Λ - Real.log (1 - ε + Real.exp (Λ - b))) - min Λ b| ≤ Real.log 2 := by
  have he : Λ - min Λ b = max (Λ - b) 0 := by
    rcases le_total Λ b with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rw [show Λ - Real.log (1 - ε + Real.exp (Λ - b)) - min Λ b =
      -(Real.log (1 - ε + Real.exp (Λ - b)) - max (Λ - b) 0) by rw [← he]; ring,
    abs_neg]
  exact flash_logMixture_clipped ε (Λ - b) hε hhalf

/-- The rare-symbol log likelihood is clipped at `a * Δ²` with the exact
Gaussian error term from the manuscript. -/
theorem flashGaussian_rareLogRatio (a Δ s ε : ℝ)
    (hΔ : 0 < Δ) (_hs : 0 ≤ s) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    let Λ : ℝ → ℝ := fun z => s * Δ^2 + 2 * Real.sqrt s * Δ * z
    |(∫ z, (Λ z - Real.log (1 - ε + Real.exp (Λ z - a * Δ^2))) ∂halfNormal) -
        Δ^2 * min s a| ≤ 2 * Real.sqrt s / Real.sqrt Real.pi * Δ + Real.log 2 := by
  intro Λ
  let M := s * Δ^2
  let D := 2 * Real.sqrt s * Δ
  let B := a * Δ^2
  let f : ℝ → ℝ := fun z => Λ z - Real.log (1 - ε + Real.exp (Λ z - B))
  let g : ℝ → ℝ := fun z => min (Λ z) B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpt (z : ℝ) : |f z - g z| ≤ Real.log 2 :=
    flash_rareLogRatio_clipped ε (Λ z) B hε hhalf
  have hclip (z : ℝ) : |g z - min M B| ≤ D * |z| := by
    have h := abs_min_sub_min_le_max (Λ z) B M B
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
    have he : Λ z - M = D * z := by dsimp [Λ, M, D]; ring
    simpa only [g, he, abs_mul, abs_of_nonneg hD] using h
  have hi : Integrable (fun z : ℝ => |z|) halfNormal := by
    simpa only [pow_one] using
      (integrable_pow_abs_of_integrable_exp_mul (X := fun z : ℝ => z)
        (show (1 : ℝ) ≠ 0 by norm_num)
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1/2) 1)
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1/2) (-1)) 1)
  have hI : Integrable (fun z : ℝ => D * |z|) halfNormal := hi.const_mul _
  have hdom (z : ℝ) : |f z - min M B| ≤ Real.log 2 + D * |z| := by
    calc
      _ = |(f z - g z) + (g z - min M B)| := by congr 1; ring
      _ ≤ |f z - g z| + |g z - min M B| := abs_add_le _ _
      _ ≤ _ := add_le_add (hpt z) (hclip z)
  have hf : Measurable f := by dsimp [f, Λ]; fun_prop
  have hb : Integrable (fun z : ℝ => Real.log 2 + D * |z|) halfNormal :=
    (integrable_const (Real.log 2)).add hI
  have hi' : Integrable (fun z => f z - min M B) halfNormal :=
    hb.mono' (hf.sub measurable_const).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hdom z)
  have hfin : Integrable f halfNormal := by
    convert hi'.add (integrable_const (min M B)) using 1
    funext z
    dsimp
    ring
  have h := abs_integral_le_integral_abs (f := fun z => f z - min M B) (μ := halfNormal)
  have hle := h.trans (integral_mono hi'.norm hb (fun z => by simpa only [Real.norm_eq_abs] using hdom z))
  rw [integral_sub hfin (integrable_const (min M B)), integral_const, integral_add
    (integrable_const (Real.log 2)) hI, integral_const_mul, integral_const,
    halfNormal_abs_mean] at hle
  simp only [probReal_univ, one_smul] at hle
  have hmin : min M B = Δ^2 * min s a := by
    dsimp [M, B]
    rw [mul_min_of_nonneg _ _ (sq_nonneg Δ), mul_comm (Δ^2) s, mul_comm (Δ^2) a]
  rw [hmin] at hle
  refine hle.trans_eq ?_
  dsimp [D]
  ring

private theorem integrable_exp_shiftLikelihood (m : ℝ) :
    Integrable (fun z => Real.exp (2 * m * z - m^2)) halfNormal := by
  have hi := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1/2) (2*m)).mul_const
    (Real.exp (-m^2))
  refine hi.congr ?_
  exact .of_forall fun z => by simp [← Real.exp_add, sub_eq_add_neg]

/-- The likelihood ratio of the shifted row has mean one under the
unshifted Gaussian row. -/
theorem halfNormal_shiftLikelihood_mean (m : ℝ) :
    (∫ z, Real.exp (2 * m * z - m^2) ∂halfNormal) = 1 := by
  have he : (fun z : ℝ => Real.exp (2 * m * z - m^2)) =
      fun z => Real.exp (-m^2) * Real.exp (2 * m * z) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integral_const_mul]
  change Real.exp (-m^2) * mgf (fun z : ℝ => z) halfNormal (2*m) = _
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add]
  convert Real.exp_zero using 1
  norm_num
  ring

/-- The weighted common-symbol part of the Gaussian mixture likelihood is
between zero and the probability of the rare symbol. -/
theorem flashGaussian_commonLogRatio (m ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    let f := fun z : ℝ => -Real.log (1 - ε + ε * Real.exp (2*m*z - m^2))
    0 ≤ (1 - ε) * (∫ z, f z ∂halfNormal) ∧
      (1 - ε) * (∫ z, f z ∂halfNormal) ≤ ε := by
  intro f
  let g : ℝ → ℝ := fun z => Real.exp (2*m*z - m^2)
  let B := -Real.log (1 - ε)
  have hd : 0 < 1 - ε := by linarith
  have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith))
  have hi : Integrable g halfNormal := integrable_exp_shiftLikelihood m
  have hg (z : ℝ) : 0 ≤ g z := Real.exp_nonneg _
  have hlow (z : ℝ) : ε * (1 - g z) ≤ f z := by
    change ε * (1 - g z) ≤ -Real.log (1 - ε + ε * g z)
    have h := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hd (mul_nonneg hε (hg z)))
    linarith
  have hu (z : ℝ) : f z ≤ B := by
    change -Real.log (1 - ε + ε * g z) ≤ -Real.log (1 - ε)
    exact neg_le_neg (Real.log_le_log hd (le_add_of_nonneg_right (mul_nonneg hε (hg z))))
  have hf : Integrable f halfNormal := by
    have hb : Integrable (fun z : ℝ => B + ε * g z) halfNormal :=
      (integrable_const B).add (hi.const_mul ε)
    have hm : Measurable f := (Real.measurable_log.comp (by fun_prop)).neg
    refine hb.mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hlow z]
    · exact (hu z).trans (le_add_of_nonneg_right (mul_nonneg hε (hg z)))
  have hl := integral_mono ((integrable_const _).sub (hi.const_mul ε)) hf
    (fun z => show ε - ε * g z ≤ f z by linarith [hlow z])
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (integrable_const _) (hi.const_mul ε), integral_const,
    integral_const_mul, halfNormal_shiftLikelihood_mean] at hl
  simp only [probReal_univ, one_smul, mul_one, sub_self] at hl
  have hupper := integral_mono hf (integrable_const B) hu
  rw [integral_const] at hupper
  simp only [probReal_univ, one_smul] at hupper
  refine ⟨mul_nonneg hd.le hl, (mul_le_mul_of_nonneg_left hupper hd.le).trans ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hd.le
  dsimp [B]
  rwa [mul_sub, mul_inv_cancel₀ hd.ne', mul_one, sub_sub_cancel] at h'

/-- The weighted pair of actual Gaussian log-likelihood integrals for the
binary mixture. Both integrals are written under the centered half-normal,
with the rare row shifted by its mean. -/
noncomputable def flashGaussianLogIntegrals (a Δ s : ℝ) : ℝ :=
  let ε := Real.exp (-a * Δ^2)
  let m := Real.sqrt s * Δ
  let Λ : ℝ → ℝ := fun z => s * Δ^2 + 2 * Real.sqrt s * Δ * z
  ε * (∫ z, Λ z - Real.log (1 - ε + Real.exp (Λ z - a * Δ^2)) ∂halfNormal) +
    (1 - ε) * (∫ z, -Real.log (1 - ε + ε * Real.exp (2*m*z - m^2)) ∂halfNormal)

/-- The manuscript's normalized error constant, for the two Gaussian
log-likelihood integrals. Identification with joint mutual information is
a separate step. -/
theorem flashGaussianLogIntegrals_bound (a Δ s : ℝ)
    (hΔ : 0 < Δ) (hs : 0 ≤ s) (hε : Real.exp (-a * Δ^2) ≤ 1 / 2) :
    |flashGaussianLogIntegrals a Δ s / (Δ^2 * Real.exp (-a * Δ^2)) - min s a| ≤
      2 * Real.sqrt s / (Real.sqrt Real.pi * Δ) + (1 + Real.log 2) / Δ^2 := by
  let ε := Real.exp (-a * Δ^2)
  let m := Real.sqrt s * Δ
  let Λ : ℝ → ℝ := fun z => s * Δ^2 + 2 * Real.sqrt s * Δ * z
  let R := ∫ z, Λ z - Real.log (1 - ε + Real.exp (Λ z - a * Δ^2)) ∂halfNormal
  let C := (1 - ε) * (∫ z, -Real.log (1 - ε + ε * Real.exp (2*m*z - m^2)) ∂halfNormal)
  have hε0 : 0 < ε := Real.exp_pos _
  have hΔ2 : 0 < Δ^2 := sq_pos_of_ne_zero hΔ.ne'
  have hden : 0 < Δ^2 * ε := mul_pos hΔ2 hε0
  have hR : |R - Δ^2 * min s a| ≤ 2 * Real.sqrt s / Real.sqrt Real.pi * Δ + Real.log 2 :=
    flashGaussian_rareLogRatio a Δ s ε hΔ hs hε0.le hε
  have hC : 0 ≤ C ∧ C ≤ ε := flashGaussian_commonLogRatio m ε hε0.le hε
  change |(ε * R + C) / (Δ^2 * ε) - min s a| ≤ _
  rw [show (ε * R + C) / (Δ^2 * ε) - min s a =
      (R - Δ^2 * min s a) / Δ^2 + C / (Δ^2 * ε) by field_simp; ring]
  have hC' : C / (Δ^2 * ε) ≤ 1 / Δ^2 := by
    calc
      _ ≤ ε / (Δ^2 * ε) := div_le_div_of_nonneg_right hC.2 hden.le
      _ = _ := by field_simp
  calc
    _ ≤ |(R - Δ^2 * min s a) / Δ^2| + |C / (Δ^2 * ε)| := abs_add_le _ _
    _ ≤ (2 * Real.sqrt s / Real.sqrt Real.pi * Δ + Real.log 2) / Δ^2 + 1 / Δ^2 := by
      rw [abs_div, abs_of_nonneg hΔ2.le, abs_of_nonneg (div_nonneg hC.1 hden.le)]
      exact add_le_add (div_le_div_of_nonneg_right hR hΔ2.le) hC'
    _ = _ := by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

end InfoTheory.PaperProofs.FadingBcStochasticOrders
