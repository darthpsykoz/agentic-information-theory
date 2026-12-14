import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The sharp algebraic product shift and the two-step Jensen bound. -/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open MeasureTheory Real

/-- The exact product-deficit expression compared in Lemma 3. -/
noncomputable def shiftDeficit (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  (2 * a₀ * b₀ + a₁ * b₀ + a₀ * b₁) / 4 - a₁ * b₁

def shiftVariation (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  |a₁ - a₀| * b₀ + a₀ * |b₁ - b₀|

/-- Lemma 3's product-shift estimate with the sharp coefficient. -/
theorem tight_product_shift {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    shiftDeficit a₀ a₁ b₀ b₁ ≤ (3 / 4 : ℝ) * shiftVariation a₀ a₁ b₀ b₁ := by
  unfold shiftDeficit shiftVariation
  rcases le_total a₀ a₁ with ha | ha <;> rcases le_total b₀ b₁ with hb | hb
  · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) hb₀, mul_nonneg ha₀ (sub_nonneg.mpr hb)]
  · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hb₁, mul_nonneg (sub_nonneg.mpr ha) hb₀]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    nlinarith only [mul_nonneg ha₁ (sub_nonneg.mpr hb), mul_nonneg ha₀ (sub_nonneg.mpr hb)]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- The specified corner attains equality, so any smaller coefficient fails. -/
theorem tight_product_shift_corner :
    shiftDeficit 1 0 1 1 = (3 / 4 : ℝ) * shiftVariation 1 0 1 1 ∧
      shiftVariation 1 0 1 1 = 1 := by
  norm_num [shiftDeficit, shiftVariation]

noncomputable def rootLogEntropy (z : ℝ) : ℝ := z * sqrt (log (1 / z))

private theorem logEntropy_tangent {z R : ℝ} (hz : 0 ≤ z) (hR : 0 < R) :
    z * log (1 / z) ≤ R * log (1 / R) + (log (1 / R) - 1) * (z - R) := by
  rcases hz.eq_or_lt with he | hpos
  · rw [← he]
    simp only [zero_mul, zero_sub]
    nlinarith only [hR]
  · have ht := Real.log_le_sub_one_of_pos (div_pos hR hpos)
    have ht' := mul_le_mul_of_nonneg_left ht hpos.le
    rw [Real.log_div hR.ne' hpos.ne'] at ht'
    have hm : z * (R / z - 1) = R - z := by field_simp
    rw [hm] at ht'
    simp only [one_div, Real.log_inv]
    nlinarith only [ht']

private theorem rootLogEntropy_bounds {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    rootLogEntropy z ∈ Set.Icc 0 1 := by
  refine ⟨mul_nonneg hz.1 (sqrt_nonneg _), ?_⟩
  rcases hz.1.eq_or_lt with he | hpos
  · simp [rootLogEntropy, ← he]
  · have hl : 0 ≤ log (1 / z) :=
      Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hz.2))
    have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (one_div_pos.mpr hpos)) hz.1
    have hdiv : z * (1 / z - 1) = 1 - z := by field_simp
    rw [hdiv] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hz.1
    have hs : (z * sqrt (log (1 / z))) ^ 2 = z * (z * log (1 / z)) := by
      rw [mul_pow, sq_sqrt hl]
      ring
    apply (sq_le_sq₀ (mul_nonneg hz.1 (sqrt_nonneg _)) (by norm_num : 0 ≤ (1 : ℝ))).mp
    nlinarith only [hmul, hs, sq_nonneg (z - 1 / 2)]

private theorem rootLogEntropy_tangent {z R : ℝ} (hz : z ∈ Set.Icc 0 1)
    (hR : 0 < R) (hR₁ : R < 1) :
    rootLogEntropy z ≤ ((2 * log (1 / R) - 1) / (2 * sqrt (log (1 / R)))) * z +
      R / (2 * sqrt (log (1 / R))) := by
  let a := log (1 / R)
  let b := log (1 / z)
  have ha : 0 < a := log_pos ((lt_div_iff₀ hR).mpr (by simpa using hR₁))
  have ha' : 0 < sqrt a := sqrt_pos.mpr ha
  have hb : 0 ≤ b := by
    rcases hz.1.eq_or_lt with he | hpos
    · simp [b, ← he]
    · exact log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hz.2))
  have hab : sqrt b * (2 * sqrt a) ≤ b + a := by
    nlinarith only [sq_nonneg (sqrt b - sqrt a), sq_sqrt ha.le, sq_sqrt hb]
  have ht := logEntropy_tangent hz.1 hR
  change z * b ≤ R * a + (a - 1) * (z - R) at ht
  change z * sqrt b ≤ ((2 * a - 1) / (2 * sqrt a)) * z + R / (2 * sqrt a)
  have h : ((2 * a - 1) / (2 * sqrt a)) * z + R / (2 * sqrt a) =
      ((2 * a - 1) * z + R) / (2 * sqrt a) := by ring
  rw [h]
  apply (le_div_iff₀ (show 0 < 2 * sqrt a by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hab hz.1
  nlinarith only [ht, hm]

/-- Lemma 4 on an arbitrary probability space, with the endpoint conventions
built into the real logarithm and multiplication. -/
theorem two_step_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hrange : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 < ∫ ω, Z ω ∂μ) :
    (∫ ω, rootLogEntropy (Z ω) ∂μ) ≤ rootLogEntropy (∫ ω, Z ω ∂μ) := by
  let R := ∫ ω, Z ω ∂μ
  have hiZ : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable 1 (by
    filter_upwards [hrange] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2)
  have hRle : R ≤ 1 := by
    calc
      R ≤ ∫ _ω : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae hiZ (integrable_const _) (by
          filter_upwards [hrange] with ω hω
          exact hω.2)
      _ = 1 := by simp
  by_cases he : R = 1
  · have hint : Integrable (fun ω => (1 : ℝ) - Z ω) μ := (integrable_const _).sub hiZ
    have hnon : 0 ≤ᵐ[μ] (fun ω => (1 : ℝ) - Z ω) := by
      filter_upwards [hrange] with ω hω
      exact sub_nonneg.mpr hω.2
    have hzero : (∫ ω, (1 : ℝ) - Z ω ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hiZ]
      simp [show (∫ ω, Z ω ∂μ) = 1 from he]
    have haz := (integral_eq_zero_iff_of_nonneg_ae hnon hint).mp hzero
    have haf : (fun ω => rootLogEntropy (Z ω)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [haz] with ω hω
      change 1 - Z ω = 0 at hω
      simp [rootLogEntropy, show Z ω = 1 by linarith]
    change _ ≤ rootLogEntropy R
    rw [integral_congr_ae haf, he]
    simp [rootLogEntropy]
  · have hRlt : R < 1 := lt_of_le_of_ne hRle he
    let a := log (1 / R)
    let c := (2 * a - 1) / (2 * sqrt a)
    let B := R / (2 * sqrt a)
    have ha : 0 < a := log_pos ((lt_div_iff₀ hR).mpr (by simpa using hRlt))
    have hb : 0 < sqrt a := sqrt_pos.mpr ha
    have hiF : Integrable (fun ω => rootLogEntropy (Z ω)) μ := by
      apply Integrable.of_bound (C := 1)
      · unfold rootLogEntropy
        fun_prop
      · filter_upwards [hrange] with ω hω
        have ht := rootLogEntropy_bounds hω
        simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have hupper : (∫ ω, rootLogEntropy (Z ω) ∂μ) ≤ ∫ ω, c * Z ω + B ∂μ := by
      apply integral_mono_ae hiF ((hiZ.const_mul c).add (integrable_const B))
      filter_upwards [hrange] with ω hω
      exact rootLogEntropy_tangent hω hR hRlt
    rw [integral_add (hiZ.const_mul c) (integrable_const B), integral_const_mul] at hupper
    have hf : c * R + B = rootLogEntropy R := by
      change ((2 * a - 1) / (2 * sqrt a)) * R + R / (2 * sqrt a) = R * sqrt a
      field_simp
      nlinarith only [congrArg (fun z : ℝ => 2 * R * z) (sq_sqrt ha.le)]
    simpa [R, hf] using hupper

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
