import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Thresholds

/-! Exact scalar channel comparisons from the intertwining converse. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

noncomputable section

/-- The thermal inverse-quadratic form after subtracting Bob's term.
The same expression covers attenuation and amplification using the
respective transmitted and complementary gains. -/
def thermalInverseDifference (a b ν c y : ℝ) : ℝ :=
  c ^ 2 / ν + 1 / (ν * (b * ν * y + a)) - b / (a * (a * y + b * ν))

/-- Both thermal-channel cases have the same nonnegative correction to
the uniform lower bound on the inverse-quadratic form. -/
theorem thermalInverseDifference_eq {a b ν c y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hy : 0 < y) :
    thermalInverseDifference a b ν c y =
      c ^ 2 / ν + (a ^ 2 - b ^ 2 * ν ^ 2) * y /
        (a * ν * (b * ν * y + a) * (a * y + b * ν)) := by
  unfold thermalInverseDifference
  have h₁ : 0 < b * ν * y + a := by positivity
  have h₂ : 0 < a * y + b * ν := by positivity
  field_simp [ha.ne', hν.ne', h₁.ne', h₂.ne']
  ring

theorem thermalInverseDifference_lower {a b ν c y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hy : 0 < y) (haν : b * ν ≤ a) :
    c ^ 2 / ν ≤ thermalInverseDifference a b ν c y := by
  rw [thermalInverseDifference_eq ha hb hν hy]
  apply le_add_of_nonneg_right
  refine div_nonneg (mul_nonneg ?_ hy.le) (by positivity)
  rw [← mul_pow, sub_nonneg]
  exact pow_le_pow_left₀ (by positivity) haν 2

/-- The additive-noise inverse-quadratic form in the rotated basis.
The noise variance is t = sigma². -/
def additiveInverseDifference (t y : ℝ) : ℝ :=
  (y + 1 / t) / (2 * t * y + 1) - 1 / (y + 2 * t)

theorem additiveInverseDifference_eq {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    additiveInverseDifference t y =
      1 / (2 * t) + (1 - 4 * t ^ 2) * y / (2 * t * (2 * t * y + 1) * (y + 2 * t)) := by
  unfold additiveInverseDifference
  have h₁ : 0 < 2 * t * y + 1 := by positivity
  have h₂ : 0 < y + 2 * t := by positivity
  field_simp [ht.ne', h₁.ne', h₂.ne']
  ring

theorem additiveInverseDifference_lower {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (ht₁ : t ≤ 1 / 2) :
    1 / (2 * t) ≤ additiveInverseDifference t y := by
  rw [additiveInverseDifference_eq ht hy]
  apply le_add_of_nonneg_right
  have hq : 0 ≤ 1 - 4 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (show 0 ≤ t + 1 / 2 by positivity)]
  exact div_nonneg (mul_nonneg hq hy.le) (by positivity)

/-- The exact scalar threshold test in the attenuator row of Table II. -/
theorem attenuator_margin_iff {η ν : ℝ} (hη : 0 < η) (hν : 1 < ν) :
    2 * (η - attenuatorBaseline ν) / η ≤ ((ν - 1) / (η * ν * (ν + 1))) / 2 ↔
      η ≤ attenuatorThreshold ν := by
  have hv : 0 < ν := by linarith
  have he : ((ν - 1) / (η * ν * (ν + 1))) / 2 =
      2 * ((ν - 1) / (4 * ν * (ν + 1))) / η := by field_simp <;> ring
  rw [he, div_le_div_iff_of_pos_right hη]
  unfold attenuatorThreshold
  constructor <;> intro h <;> linarith

/-- The exact scalar threshold test in the amplifier row of Table II. -/
theorem amplifier_margin_iff {k ν : ℝ} (hk : 0 < k) (hν : 1 < ν) :
    2 * (k + 1 - k * ν) / ((k + 1) * (ν - 1)) ≤
      ((ν + 1) / ((k + 1) * ν * (ν - 1))) / 2 ↔
      amplifierThreshold k ≤ k * (ν - 1) / 2 := by
  have hν0 : 0 < ν := by linarith
  have hn : 0 < ν - 1 := sub_pos.mpr hν
  have he := amplifierThreshold_iff hk (show 0 ≤ k * (ν - 1) / 2 by positivity)
  have harg : 1 + 2 * (k * (ν - 1) / 2) / k = ν := by
    field_simp <;> ring
  rw [harg] at he
  rw [he, div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ (show 0 < (k + 1) * (ν - 1) by positivity)
    nlinarith only [h]
  · intro h
    have hh := mul_le_mul_of_nonneg_right h
      (show 0 ≤ (k + 1) * (ν - 1) by positivity)
    nlinarith only [hh]

/-- The exact scalar threshold test in the additive-noise row of Table II. -/
theorem additive_margin_iff {t : ℝ} (ht : 0 < t) :
    (1 - 2 * t) / t ≤ (1 / (2 * t)) / 2 ↔ (3 / 8 : ℝ) ≤ t := by
  rw [div_div, div_le_div_iff₀ ht (by positivity)]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ ht
    nlinarith only [h]
  · intro h
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le]

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
