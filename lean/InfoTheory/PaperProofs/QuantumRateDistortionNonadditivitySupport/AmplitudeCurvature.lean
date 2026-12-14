import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact differential identities on the nonzero branch of the amplitude-damping curve. -/

open Real Set Filter

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

noncomputable section

/-- The smaller output probability of the amplitude-damping witness. -/
def dampingPopulation (p D : ℝ) : ℝ := (Real.sqrt (1 - D) - p) ^ 2 / (1 - p)

/-- The amplitude-damping curve, including its zero branch. -/
def dampingCurve (p D : ℝ) : ℝ :=
  if D ≤ 1 - p ^ 2 then binaryEntropy (dampingPopulation p D) else 0

/-- The derivative in the paper's equation `A-prime`. -/
def dampingSlope (p D : ℝ) : ℝ :=
  let z := Real.sqrt (1 - D)
  let q := dampingPopulation p D
  (-(z - p) / ((1 - p) * z * Real.log 2)) * (Real.log (1 - q) - Real.log q)

/-- The numerator of `A''` in the paper's equation `A-double-prime`. -/
def dampingCurvatureNumerator (p D : ℝ) : ℝ :=
  p * Real.log ((1 - dampingPopulation p D) / dampingPopulation p D) -
    2 * Real.sqrt (1 - D) / (1 - dampingPopulation p D)

private theorem sqrt_sub_derivative {D : ℝ} (hD : D < 1) :
    HasDerivAt (fun t => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - D))) D := by
  have h := (Real.hasDerivAt_sqrt (sub_ne_zero.mpr hD.ne')).comp D
    ((hasDerivAt_const (x := D) (1 : ℝ)).sub (hasDerivAt_id D))
  convert h using 1
  · rfl
  · ring

private theorem damping_domain {p D : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1)
    (hD₀ : 0 ≤ D) (hD₁ : D < 1 - p ^ 2) :
    p < Real.sqrt (1 - D) ∧ Real.sqrt (1 - D) ≤ 1 ∧
      0 < dampingPopulation p D ∧ dampingPopulation p D ≤ 1 - p := by
  have hp : 0 ≤ p := by linarith
  have hr : 0 < 1 - p := by linarith
  have hz₀ : p < Real.sqrt (1 - D) := by
    calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp).symm
      _ < Real.sqrt (1 - D) := Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  have hz₁ : Real.sqrt (1 - D) ≤ 1 := by
    calc Real.sqrt (1 - D) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨hz₀, hz₁, ?_, ?_⟩
  · exact div_pos (pow_pos (sub_pos.mpr hz₀) _) hr
  · unfold dampingPopulation
    apply (div_le_iff₀ hr).mpr
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hz₀.le) (sub_le_sub_right hz₁ p) 2
    nlinarith

private theorem damping_population_derivative {p D : ℝ} (hp₁ : p < 1) (hD : D < 1) :
    HasDerivAt (dampingPopulation p)
      (-(Real.sqrt (1 - D) - p) / ((1 - p) * Real.sqrt (1 - D))) D := by
  have hz : 0 < Real.sqrt (1 - D) := Real.sqrt_pos.mpr (by linarith)
  have h := ((((sqrt_sub_derivative hD).sub_const p).pow 2).div_const (1 - p))
  convert h using 1
  · rfl
  · field_simp [hz.ne', sub_ne_zero.mpr hp₁.ne']
    ring

/-- The first derivative of the exact qubit amplitude-damping curve. -/
theorem dampingCurve_hasDerivAt {p D : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1)
    (hD₀ : 0 ≤ D) (hD₁ : D < 1 - p ^ 2) : HasDerivAt (dampingCurve p) (dampingSlope p D) D := by
  let q := dampingPopulation p D
  have hD : D < 1 := hD₁.trans_le (by nlinarith)
  obtain ⟨hz₀, hz₁, hq₀, hq₁⟩ := damping_domain hp₀ hp₁ hD₀ hD₁
  have hq : q < 1 := by linarith [hq₁]
  have hbin : HasDerivAt Real.binEntropy (Real.log (1 - q) - Real.log q) q := by
    have hd := (Real.differentiableAt_binEntropy hq₀.ne' hq.ne).hasDerivAt
    rwa [Real.deriv_binEntropy] at hd
  have he : HasDerivAt binaryEntropy ((Real.log (1 - q) - Real.log q) / Real.log 2) q := by
    apply (hbin.div_const (Real.log 2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq₀ hq] with t ht
    exact Known.binaryEntropy_eq_binEntropy ht.1.le ht.2.le
  have horig := he.comp D (damping_population_derivative hp₁ hD)
  refine (show HasDerivAt (fun t => binaryEntropy (dampingPopulation p t)) (dampingSlope p D) D by
    convert horig using 1
    · rfl
    · unfold dampingSlope
      dsimp [q]
      rw [div_mul_eq_mul_div, div_mul_div_comm]
      ac_rfl).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hD₁] with t ht
  simp [dampingCurve, (show t < 1 - p ^ 2 from ht).le]

private theorem log_slope_algebra (z p q r : ℝ) (hz : z ≠ 0) (hr : r ≠ 0)
    (hq : q ≠ 0) (hd : 1 - q ≠ 0) (hp : z - p ≠ 0) (hqp : r * q = (z - p) ^ 2) :
    1 / (z * (z - p) * (1 - q)) =
      (0 - (-(z - p) / (r * z))) / (1 - q) - (-(z - p) / (r * z)) / q := by
  field_simp [hz, hr, hq, hd, hp]
  linear_combination hqp

private theorem curvature_join (z p q r L a b : ℝ) (hz : z ≠ 0) (hr : r ≠ 0)
    (hL : L ≠ 0) (hd : 1 - q ≠ 0) (hp : z - p ≠ 0) :
    (p * (a - b) - 2 * z / (1 - q)) / (2 * r * z ^ 3 * L) =
      p / (2 * r * z ^ 3 * L) * (a - b) +
      (-(z - p) / (r * z * L)) * (1 / (z * (z - p) * (1 - q))) := by
  field_simp [hz, hr, hL, hd, hp]
  ring

/-- The second derivative on `0 < D < 1-p²`, with the manuscript's exact coefficient. -/
theorem dampingSlope_hasDerivAt {p D : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1)
    (hD₀ : 0 ≤ D) (hD₁ : D < 1 - p ^ 2) :
    HasDerivAt (dampingSlope p)
      (dampingCurvatureNumerator p D / (2 * (1 - p) * (Real.sqrt (1 - D)) ^ 3 * Real.log 2)) D := by
  let z := Real.sqrt (1 - D)
  let q := dampingPopulation p D
  let r := 1 - p
  have hD : D < 1 := hD₁.trans_le (by nlinarith)
  obtain ⟨hpz, _, hq₀, hq₁⟩ := damping_domain hp₀ hp₁ hD₀ hD₁
  have hq : q < 1 := by linarith [hq₁]
  have hr : r ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hz : z ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hD)).ne'
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpop := damping_population_derivative hp₁ hD
  have hleft := ((hasDerivAt_const (x := D) (1 : ℝ)).sub hpop).log (sub_ne_zero.mpr hq.ne')
  have hright := hpop.log hq₀.ne'
  have hlog : HasDerivAt (fun t => Real.log (1 - dampingPopulation p t) - Real.log (dampingPopulation p t))
      (1 / (z * (z - p) * (1 - q))) D := by
    convert hleft.sub hright using 1
    change 1 / (z * (z - p) * (1 - q)) =
      (0 - (-(z - p) / (r * z))) / (1 - q) - (-(z - p) / (r * z)) / q
    have hqp : r * q = (z - p) ^ 2 := by
      change r * ((z - p) ^ 2 / r) = _
      field_simp
    exact log_slope_algebra z p q r hz hr hq₀.ne' (sub_ne_zero.mpr hq.ne')
      (sub_ne_zero.mpr hpz.ne') hqp
  have hy := sqrt_sub_derivative hD
  have hfac : HasDerivAt (fun t => -(Real.sqrt (1 - t) - p) / (r * Real.sqrt (1 - t) * Real.log 2))
      (p / (2 * r * z ^ 3 * Real.log 2)) D := by
    have hb : r * z * Real.log 2 ≠ 0 := mul_ne_zero (mul_ne_zero hr hz) hL
    convert ((hy.sub_const p).neg.div ((hy.const_mul r).mul_const (Real.log 2)) hb) using 1
    change p / (2 * r * z ^ 3 * Real.log 2) =
      (-(-1 / (2 * z)) * (r * z * Real.log 2) - (-(z - p)) *
        (r * (-1 / (2 * z)) * Real.log 2)) / (r * z * Real.log 2) ^ 2
    field_simp [hr, hz, hL]
    ring
  convert hfac.mul hlog using 1
  · rfl
  · unfold dampingCurvatureNumerator
    change (p * Real.log ((1 - q) / q) - 2 * z / (1 - q)) / (2 * r * z ^ 3 * Real.log 2) =
      p / (2 * r * z ^ 3 * Real.log 2) * (Real.log (1 - q) - Real.log q) +
      (-(z - p) / (r * z * Real.log 2)) * (1 / (z * (z - p) * (1 - q)))
    rw [Real.log_div (sub_ne_zero.mpr hq.ne') hq₀.ne']
    exact curvature_join z p q r (Real.log 2) (Real.log (1 - q)) (Real.log q)
      hz hr hL (sub_ne_zero.mpr hq.ne') (sub_ne_zero.mpr hpz.ne')

/-- The sign-controlling curvature numerator strictly increases from its value at zero. -/
theorem dampingCurvatureNumerator_strictMono {p : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1) :
    StrictMonoOn (dampingCurvatureNumerator p) (Ico 0 (1 - p ^ 2)) := by
  intro a ha b hb hab
  obtain ⟨hza, _, hqa, hqa'⟩ := damping_domain hp₀ hp₁ ha.1 ha.2
  obtain ⟨hzb, _, hqb, hqb'⟩ := damping_domain hp₀ hp₁ hb.1 hb.2
  have hpa : 0 < p := by linarith
  have hza' : 0 < Real.sqrt (1 - a) := hpa.trans hza
  have hzb' : 0 < Real.sqrt (1 - b) := hpa.trans hzb
  have Hz : Real.sqrt (1 - b) < Real.sqrt (1 - a) := by
    apply Real.sqrt_lt_sqrt (by nlinarith [hb.2])
    linarith
  have Hq : dampingPopulation p b < dampingPopulation p a := by
    unfold dampingPopulation
    exact div_lt_div_of_pos_right
      (pow_lt_pow_left₀ (sub_lt_sub_right Hz p) (sub_nonneg.mpr hzb.le) (by decide : 2 ≠ 0))
      (sub_pos.mpr hp₁)
  have hA : 0 < 1 - dampingPopulation p a := by linarith
  have hB : 0 < 1 - dampingPopulation p b := by linarith
  have hl : (1 - dampingPopulation p a) / dampingPopulation p a <
      (1 - dampingPopulation p b) / dampingPopulation p b := by
    rw [div_lt_div_iff₀ hqa hqb]
    nlinarith
  have hlog := Real.strictMonoOn_log (div_pos hA hqa) (div_pos hB hqb) hl
  have hd : 2 * Real.sqrt (1 - b) / (1 - dampingPopulation p b) <
      2 * Real.sqrt (1 - a) / (1 - dampingPopulation p a) := by
    apply (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left Hz (by norm_num)) hB).trans_le
    exact div_le_div_of_nonneg_left (by positivity) hA (by linarith)
  unfold dampingCurvatureNumerator
  exact sub_lt_sub (mul_lt_mul_of_pos_left hlog hpa) hd

/-- The endpoint curvature numerator has the sign of `biasFunction p - 2`. -/
theorem dampingCurvatureNumerator_zero {p : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1) :
    dampingCurvatureNumerator p 0 = (biasFunction p - 2) / p := by
  have hp : 0 < p := by linarith
  have hr : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hq : dampingPopulation p 0 = 1 - p := by
    unfold dampingPopulation
    rw [sub_zero, Real.sqrt_one]
    field_simp
  rw [dampingCurvatureNumerator, hq, sub_sub_cancel, sub_zero, Real.sqrt_one, mul_one, biasFunction]
  field_simp [hp.ne']

end

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
