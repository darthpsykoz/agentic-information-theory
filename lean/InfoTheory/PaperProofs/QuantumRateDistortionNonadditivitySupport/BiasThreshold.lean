import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! The exact scalar source-bias threshold and its certified bracket. -/

open Set Real

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

noncomputable section

/-- The left side of the source-bias threshold equation. -/
def biasFunction (p : ℝ) : ℝ := p ^ 2 * Real.log (p / (1 - p))

theorem biasFunction_strictMono : StrictMonoOn biasFunction (Ico (1 / 2 : ℝ) 1) := by
  intro p hp b hb hpb
  have hp0 : 0 < p := by linarith [hp.1]
  have hbp : 0 < b := hp0.trans hpb
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  have hratio : p / (1 - p) < b / (1 - b) := by
    rw [div_lt_div_iff₀ hp1 hb1]
    nlinarith
  have hlog := Real.strictMonoOn_log (div_pos hp0 hp1) (div_pos hbp hb1) hratio
  have hlog₀ : 0 ≤ Real.log (p / (1 - p)) :=
    Real.log_nonneg ((one_le_div hp1).mpr (by linarith [hp.1]))
  unfold biasFunction
  exact (mul_le_mul_of_nonneg_right (by nlinarith) hlog₀).trans_lt
    (mul_lt_mul_of_pos_left hlog (by positivity))

/-- Lower and upper finite-series bounds for the logarithm of `(1+x)/(1-x)`. -/
theorem log_scaled_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    let terms : ℝ := ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)
    2 * terms ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤ 2 * terms + 2 * (x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  dsimp
  constructor
  · linarith [Real.sum_range_le_log_div hx hx' n]
  · linarith [Real.log_div_le_sum_range_add hx hx' n]

/-- Rational enclosure of `ln 2` used in the source-bias and entropy certificates. -/
theorem log_two_certificate : (693147180 / 10 ^ 9 : ℝ) < Real.log 2 ∧
    Real.log 2 < (693147181 / 10 ^ 9 : ℝ) := by
  have he : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  have h := log_scaled_bounds (x := 1 / 3) (by norm_num) (by norm_num) 12
  dsimp at h
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

private theorem bias_lower_sign : biasFunction (915693 / 10 ^ 6) < 2 := by
  let p : ℝ := 915693 / 10 ^ 6
  let x : ℝ := (p - 8 * (1 - p)) / (p + 8 * (1 - p))
  have he : p / (1 - p) = 2 ^ 3 * ((1 + x) / (1 - x)) := by norm_num [p, x]
  have h := (log_scaled_bounds (x := x) (by norm_num [p, x]) (by norm_num [p, x]) 8).2
  rw [show (915693 / 10 ^ 6 : ℝ) = p from rfl, biasFunction, he,
    Real.log_mul (by norm_num) (by norm_num [p, x]), Real.log_pow]
  have hpos : 0 < p ^ 2 := by norm_num [p]
  apply (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left log_two_certificate.2 (by norm_num : (0 : ℝ) < 3)) h) hpos).trans_le
  norm_num [Finset.sum_range_succ, p, x]

private theorem bias_upper_sign : 2 < biasFunction (915694 / 10 ^ 6) := by
  let p : ℝ := 915694 / 10 ^ 6
  let x : ℝ := (p - 8 * (1 - p)) / (p + 8 * (1 - p))
  have he : p / (1 - p) = 2 ^ 3 * ((1 + x) / (1 - x)) := by norm_num [p, x]
  have h := (log_scaled_bounds (x := x) (by norm_num [p, x]) (by norm_num [p, x]) 8).1
  rw [show (915694 / 10 ^ 6 : ℝ) = p from rfl, biasFunction, he,
    Real.log_mul (by norm_num) (by norm_num [p, x]), Real.log_pow]
  have hpos : 0 < p ^ 2 := by norm_num [p]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left log_two_certificate.1 (by norm_num : (0 : ℝ) < 3)) h) hpos)
  norm_num [Finset.sum_range_succ, p, x]

/-- The unique root and its exact open rational bracket, as in Theorem 3. -/
theorem exists_biasThreshold :
    ∃ p, p ∈ Ioo (915693 / 10 ^ 6 : ℝ) (915694 / 10 ^ 6) ∧ biasFunction p = 2 ∧
      ∀ q ∈ Ioo (1 / 2 : ℝ) 1, biasFunction q = 2 → q = p := by
  let l : ℝ := 915693 / 10 ^ 6
  let r : ℝ := 915694 / 10 ^ 6
  have hlr : l ≤ r := by norm_num [l, r]
  have hcont : ContinuousOn biasFunction (Icc l r) := by
    intro p hp
    have hp' : p < 1 := hp.2.trans_lt (by norm_num [r])
    have hp₀ : 0 < p := (by norm_num [l] : 0 < l).trans_le hp.1
    unfold biasFunction
    have hden : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr hp'.ne'
    have hratio : ContinuousAt (fun p : ℝ => p / (1 - p)) p :=
      continuousAt_id.div ((continuous_const.sub continuous_id).continuousAt) hden
    have hlog : ContinuousAt (fun q : ℝ => Real.log (q / (1 - q))) p :=
      hratio.log (div_ne_zero hp₀.ne' hden)
    exact ((continuous_id.pow 2).continuousAt.mul hlog).continuousWithinAt
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc hlr hcont ⟨bias_lower_sign.le, bias_upper_sign.le⟩
  have hpL : l < p := lt_of_le_of_ne hp.1 (fun h => bias_lower_sign.ne ((congrArg biasFunction h).trans he))
  have hpR : p < r := lt_of_le_of_ne hp.2 (fun h => bias_upper_sign.ne (he.symm.trans (congrArg biasFunction h)))
  refine ⟨p, ⟨hpL, hpR⟩, he, fun q hq hEq => biasFunction_strictMono.injOn ?_ ?_ (hEq.trans he.symm)⟩
  · exact ⟨hq.1.le, hq.2⟩
  · exact ⟨(by norm_num [l] : 1 / 2 ≤ l).trans hp.1, hpR.trans (by norm_num [r])⟩

end

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
