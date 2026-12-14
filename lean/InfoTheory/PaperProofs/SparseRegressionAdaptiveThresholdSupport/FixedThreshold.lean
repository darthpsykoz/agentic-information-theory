import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Exact limit and integer cutoff in the fixed-support theorem. -/

open Real Filter
open scoped Topology

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- The information threshold evaluated at noise scale (p^{-\alpha}). -/
noncomputable def fixedSupportInfoThreshold (k : ℕ) (α p : ℝ) : ℝ :=
  (2 * k * log (p/k)) / log (1 + (k : ℝ) * p ^ (2*α))

private theorem fixedSupportInfoThreshold_real_limit {k : ℕ} (hk : 0 < k)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fixedSupportInfoThreshold k α) atTop (𝓝 ((k : ℝ) / α)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpw : Tendsto (fun p : ℝ => p ^ (-(2*α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hkpow : Tendsto (fun p : ℝ => (k : ℝ) + p ^ (-(2*α))) atTop (𝓝 (k : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hpw
  have hlp := (continuousAt_log hkR.ne').tendsto.comp hkpow
  have hlog := hlp.div_atTop tendsto_log_atTop
  have h₁ : Tendsto (fun p : ℝ => 1 - log k / log p) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_log_atTop.const_div_atTop (log k))
  have h₂ : Tendsto (fun p : ℝ => 2*α + log ((k : ℝ) + p ^ (-(2*α))) / log p)
      atTop (𝓝 (2*α)) := by
    simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add hlog
  have h := ((tendsto_const_nhds (x := (2*k : ℝ))).mul h₁).div h₂ (by positivity : 2*α ≠ 0)
  have hlimit : (2*k*(1 : ℝ))/(2*α) = (k : ℝ)/α := by ring
  rw [hlimit] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hlogp : 0 < log p := log_pos hp
  have hpos : 0 < p ^ (2*α) := rpow_pos_of_pos hp₀ _
  have hpw_eq : p ^ (2*α) * ((k : ℝ) + p ^ (-(2*α))) =
      1+(k : ℝ)*p^(2*α) := by
    rw [rpow_neg hp₀.le, mul_add, mul_inv_cancel₀ hpos.ne']
    ring
  have hden : log (1 + (k : ℝ) * p ^ (2*α)) =
      2*α * log p + log ((k : ℝ) + p ^ (-(2*α))) := by
    rw [← hpw_eq, log_mul hpos.ne' (by positivity), log_rpow hp₀]
  unfold fixedSupportInfoThreshold
  rw [log_div hp₀.ne' hkR.ne', hden]
  have hden₀ : 2*α * log p + log ((k : ℝ) + p ^ (-(2*α))) ≠ 0 := by
    rw [← hden]
    exact (log_pos (by linarith [mul_pos hkR hpos])).ne'
  change (2*k * (1 - log k / log p)) / (2*α + log ((k : ℝ) + p ^ (-(2*α))) / log p) = _
  field_simp [hlogp.ne',hden₀] <;> ring

/-- For fixed positive (k,\alpha), the information threshold tends to (k/\alpha)
along the ambient dimensions of the regression instances. -/
theorem fixedSupportInfoThreshold_limit {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℕ => fixedSupportInfoThreshold k α p) atTop (𝓝 ((k : ℝ) / α)) :=
  (fixedSupportInfoThreshold_real_limit hk hα).comp tendsto_natCast_atTop_atTop

/-- The equality case belongs to the lower-sample regime. -/
theorem fixedSupportIntegerCutoff {k n : ℕ} {α : ℝ} (hα : 0 < α) :
    ⌊(k : ℝ) / α⌋₊ + 1 ≤ n ↔ (k : ℝ) < α * n := by
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity), div_lt_iff₀ hα, mul_comm]

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
