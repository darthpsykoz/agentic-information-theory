import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Exact algebra and limits for the thermal-channel thresholds. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter
open scoped Topology

noncomputable section

/-- The anti-degradability boundary in the attenuator parameter nu. -/
def attenuatorBaseline (ν : ℝ) : ℝ := ν / (ν + 1)

/-- The sharp perpendicular threshold in the attenuator parameter nu. -/
def attenuatorThreshold (ν : ℝ) : ℝ := attenuatorBaseline ν + (ν - 1) / (4 * ν * (ν + 1))

/-- The parallel-squeezing threshold on the thermal attenuator. -/
def attenuatorParallel (ν : ℝ) : ℝ := Real.sqrt (2 * ν ^ 2 - 1) / (Real.sqrt (2 * ν ^ 2 - 1) + 1)

/-- The sharp perpendicular-noise threshold for amplifier gain 1+k. -/
def amplifierThreshold (k : ℝ) : ℝ := (3 - 4 * k + Real.sqrt (16 * k ^ 2 + 8 * k + 9)) / 16

/-- The parallel-noise threshold for amplifier gain 1+k. -/
def amplifierParallel (k : ℝ) : ℝ := (Real.sqrt (k ^ 2 + k + 1 / 2) - k) / 2

theorem amplifierParallel_eq_gain (k : ℝ) :
    amplifierParallel k = (Real.sqrt (((k + 1) ^ 2 + k ^ 2) / 2) - k) / 2 := by
  unfold amplifierParallel
  congr 3
  ring

/-- The quadratic threshold characterization from the amplifier branch of
Theorem 1. Here x = k N_B, and nu = 1 + 2 N_B. -/
theorem amplifierThreshold_iff {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    amplifierThreshold k ≤ x ↔
      4 * (1 + 2 * x / k) * (k + 1 - k * (1 + 2 * x / k)) ≤ (1 + 2 * x / k) + 1 := by
  let q := 16 * k ^ 2 + 8 * k + 9
  let r := Real.sqrt q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = q := Real.sq_sqrt hq
  have hsmall : |4 * k - 3| < r := (sq_lt_sq₀ (abs_nonneg _) hr).mp (by
    rw [sq_abs, hsq]
    dsimp [q]
    nlinarith)
  have hpositive : 0 < 16 * x + 4 * k - 3 + r := by
    linarith [(abs_lt.mp hsmall).1]
  have hp :
      (16 * x + 4 * k - 3 - r) * (16 * x + 4 * k - 3 + r) =
        32 * (8 * x ^ 2 + (4 * k - 3) * x - k) := by
    dsimp [q] at hsq
    nlinarith only [hsq]
  have hp' : 0 ≤ 16 * x + 4 * k - 3 - r ↔ 0 ≤ 8 * x ^ 2 + (4 * k - 3) * x - k := by
    rw [← mul_nonneg_iff_of_pos_right hpositive, hp, mul_nonneg_iff_of_pos_left (by norm_num)]
  have halg :
      ((1 + 2 * x / k) + 1 - 4 * (1 + 2 * x / k) * (k + 1 - k * (1 + 2 * x / k))) * k
        = 2 * (8 * x ^ 2 + (4 * k - 3) * x - k) := by
    field_simp [hk.ne']
    ring
  constructor
  · intro h
    have h' := hp'.mp (show 0 ≤ 16 * x + 4 * k - 3 - r by
      change (3 - 4 * k + r) / 16 ≤ x at h
      linarith)
    apply sub_nonneg.mp
    rw [← mul_nonneg_iff_of_pos_right hk, halg]
    positivity
  · intro h
    have h' : 0 ≤ ((1 + 2 * x / k) + 1 -
        4 * (1 + 2 * x / k) * (k + 1 - k * (1 + 2 * x / k))) * k :=
      mul_nonneg (sub_nonneg.mpr h) hk.le
    rw [halg] at h'
    have := hp'.mpr (by linarith : 0 ≤ 8 * x ^ 2 + (4 * k - 3) * x - k)
    change (3 - 4 * k + r) / 16 ≤ x
    linarith

/-- The exact first crossing of the amplifier threshold curve with the
multimode Gaussian threshold, in excess-gain coordinates. -/
theorem amplifierThreshold_at_one_third : amplifierThreshold (1 / 3) = 1 / 3 := by
  have h : Real.sqrt (16 * (1 / 3 : ℝ) ^ 2 + 8 * (1 / 3) + 9) = 11 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 3)]
    congr 1
    norm_num
  norm_num [amplifierThreshold, h]

private theorem amplifier_gap_identity {k : ℝ} (hk : 0 ≤ k) :
    amplifierThreshold k - amplifierParallel k =
    4 * (2 * k + 1) /
      ((4 * k + 3 + Real.sqrt (16 * k ^ 2 + 8 * k + 9) + 8 * Real.sqrt (k ^ 2 + k + 1 / 2)) *
      ((4 * k + 3) * Real.sqrt (16 * k ^ 2 + 8 * k + 9) + (16 * k ^ 2 + 16 * k + 7))) := by
  let a := 4 * k + 3
  let b := Real.sqrt (16 * k ^ 2 + 8 * k + 9)
  let c := 8 * Real.sqrt (k ^ 2 + k + 1 / 2)
  let d := 16 * k ^ 2 + 16 * k + 7
  have hsum : 0 < a + b + c := by dsimp [a, b, c]; positivity
  have hsum' : 0 < a * b + d := by dsimp [a, b, d]; positivity
  have hb : b ^ 2 = 16 * k ^ 2 + 8 * k + 9 := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = 64 * (k ^ 2 + k + 1 / 2) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hfirst : (a + b - c) * (a + b + c) = 2 * (a * b - d) := by
    dsimp [a, d]
    nlinarith only [hb, hc]
  have hsecond : (a * b - d) * (a * b + d) = 32 * (2 * k + 1) := by
    calc
      _ = a ^ 2 * b ^ 2 - d ^ 2 := by ring
      _ = _ := by rw [hb]; dsimp [a, d]; ring
  have hgap : amplifierThreshold k - amplifierParallel k = (a + b - c) / 16 := by
    unfold amplifierThreshold amplifierParallel
    change (3 - 4 * k + b) / 16 - (Real.sqrt (k ^ 2 + k + 1 / 2) - k) / 2 = _
    dsimp [a, c]
    ring
  rw [hgap]
  change _ = 4 * (2 * k + 1) / ((a + b + c) * (a * b + d))
  apply (div_eq_div_iff (by norm_num) (mul_pos hsum hsum').ne').mpr
  calc
    _ = ((a + b - c) * (a + b + c)) * (a * b + d) := by ring
    _ = _ := by rw [hfirst, mul_assoc, hsecond]; ring

/-- Strict amplifier part of Proposition 1, with excess gain k = G - 1. -/
theorem amplifierParallel_lt_threshold {k : ℝ} (hk : 0 < k) :
    amplifierParallel k < amplifierThreshold k := by
  apply sub_pos.mp
  rw [amplifier_gap_identity hk.le]
  positivity

/-- Strict attenuator part of Proposition 1. -/
theorem attenuatorThreshold_lt_parallel {ν : ℝ} (hν : 1 < ν) :
    attenuatorThreshold ν < attenuatorParallel ν := by
  have hν0 : 0 < ν := by linarith
  have hz2 : 0 ≤ 2 * ν ^ 2 - 1 := by nlinarith
  let z := Real.sqrt (2 * ν ^ 2 - 1)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hs : z ^ 2 = 2 * ν ^ 2 - 1 := Real.sq_sqrt hz2
  have hden : 0 < 3 * ν + 1 := by positivity
  have hnum : 0 < 4 * ν ^ 2 + ν - 1 := by nlinarith
  have hfactor : (3 * ν + 1)^2 * (2 * ν^2 - 1) - (4 * ν^2 + ν - 1)^2 =
      2 * (ν - 1) * (ν + 1)^3 := by ring
  have hsq : (4 * ν ^ 2 + ν - 1)^2 < ((3 * ν + 1) * z)^2 := by
    rw [mul_pow, hs]
    linarith [show 0 < 2 * (ν - 1) * (ν + 1)^3 by positivity [sub_pos.mpr hν], hfactor]
  have hlt := (sq_lt_sq₀ hnum.le (mul_nonneg hden.le hz)).mp hsq
  have he : attenuatorThreshold ν = (4 * ν ^ 2 + ν - 1) / (4 * ν * (ν + 1)) := by
    unfold attenuatorThreshold attenuatorBaseline
    field_simp <;> ring
  rw [he]
  change _ < z / (z + 1)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hlt]

/-- The low-gain limiting values in Proposition 1. -/
theorem amplifierThreshold_and_parallel_low_gain :
    Tendsto amplifierThreshold (𝓝[>] 0) (𝓝 (3 / 8)) ∧
      Tendsto amplifierParallel (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt 2))) := by
  have h₁ : Continuous amplifierThreshold := by unfold amplifierThreshold; fun_prop
  have h₂ : Continuous amplifierParallel := by unfold amplifierParallel; fun_prop
  have hv : amplifierThreshold 0 = 3 / 8 := by norm_num [amplifierThreshold]
  have hv₂ : amplifierParallel 0 = 1 / (2 * Real.sqrt 2) := by
    norm_num [amplifierParallel, Real.sqrt_div]
    ring
  exact ⟨hv ▸ h₁.continuousAt.continuousWithinAt, hv₂ ▸ h₂.continuousAt.continuousWithinAt⟩

/-- Proposition 1's high-gain asymptotic coefficient. -/
theorem amplifier_gap_high_gain :
    Tendsto (fun k => k ^ 2 * (amplifierThreshold k - amplifierParallel k)) atTop (𝓝 (1 / 64)) := by
  let B (u : ℝ) := Real.sqrt (16 + 8 * u + 9 * u ^ 2)
  let C (u : ℝ) := Real.sqrt (1 + u + u ^ 2 / 2)
  let F (u : ℝ) :=
    (4 * (2 + u)) /
      ((4 + 3 * u + B u + 8 * C u) * ((4 + 3 * u) * B u + (16 + 16 * u + 7 * u ^ 2)))
  have hB (k : ℝ) (hk : 0 < k) : Real.sqrt (16 * k ^ 2 + 8 * k + 9) = k * B k⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk.le (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (by positivity), mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp <;> ring
  have hC (k : ℝ) (hk : 0 < k) : Real.sqrt (k ^ 2 + k + 1 / 2) = k * C k⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk.le (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (by positivity), mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp <;> ring
  have hcont : ContinuousAt F 0 := by
    have hnum : ContinuousAt (fun u : ℝ => 4 * (2 + u)) 0 := by fun_prop
    have hden : ContinuousAt (fun u : ℝ =>
        (4 + 3 * u + B u + 8 * C u) * ((4 + 3 * u) * B u + (16 + 16 * u + 7 * u ^ 2))) 0 := by
      dsimp only [B, C]
      fun_prop
    exact hnum.div hden (by norm_num [B, C])
  have hzero : F 0 = 1 / 64 := by norm_num [F, B, C]
  rw [← hzero]
  refine (hcont.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  change F k⁻¹ = k ^ 2 * (amplifierThreshold k - amplifierParallel k)
  rw [amplifier_gap_identity hk.le, hB k hk, hC k hk]
  have hfac : 4 * k + 3 + k * B k⁻¹ + 8 * (k * C k⁻¹) =
      k * (4 + 3 * k⁻¹ + B k⁻¹ + 8 * C k⁻¹) := by field_simp <;> ring
  have hfac' : (4 * k + 3) * (k * B k⁻¹) + (16 * k ^ 2 + 16 * k + 7) =
      k ^ 2 * ((4 + 3 * k⁻¹) * B k⁻¹ + (16 + 16 * k⁻¹ + 7 * (k⁻¹) ^ 2)) := by
    field_simp <;> ring
  rw [hfac, hfac']
  let a := (4 + 3 * k⁻¹ + B k⁻¹ + 8 * C k⁻¹) *
    ((4 + 3 * k⁻¹) * B k⁻¹ + (16 + 16 * k⁻¹ + 7 * (k⁻¹) ^ 2))
  have ha : 0 < a := by dsimp [a, B, C]; positivity
  have he : k * (4 * (2 + k⁻¹)) = 4 * (2 * k + 1) := by field_simp <;> ring
  change (4 * (2 + k⁻¹)) / a =
    k ^ 2 * (4 * (2 * k + 1) / (k * (4 + 3 * k⁻¹ + B k⁻¹ + 8 * C k⁻¹) *
      (k ^ 2 * ((4 + 3 * k⁻¹) * B k⁻¹ + (16 + 16 * k⁻¹ + 7 * (k⁻¹) ^ 2)))))
  rw [← he, show k * (4 + 3 * k⁻¹ + B k⁻¹ + 8 * C k⁻¹) *
      (k ^ 2 * ((4 + 3 * k⁻¹) * B k⁻¹ + (16 + 16 * k⁻¹ + 7 * (k⁻¹) ^ 2))) =
      k ^ 3 * a by unfold a; ring]
  field_simp <;> ring

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
