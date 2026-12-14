import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Scalar identities and limits for the covariance-preserving two-scale family. -/

open Finset Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

/-- The broad Gaussian scale in the common-scale mixture. -/
noncomputable def broadScale (ε : ℝ) : ℝ :=
  Real.sqrt ((1 - (1 - ε) * ε ^ 2) / ε)

private theorem broad_numerator_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    7 / 8 < 1 - (1 - ε) * ε ^ 2 := by
  have hp := mul_pos (show 0 < 1 / 2 - ε by linarith)
    (show 0 < 1 / 4 + ε / 2 - ε ^ 2 by nlinarith [mul_pos h0 (show 0 < 1 / 2 - ε by linarith)])
  nlinarith only [hp]

theorem twoScale_variance {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (1 - ε) * ε ^ 2 + ε * broadScale ε ^ 2 = 1 := by
  have hn : 0 < 1 - (1 - ε) * ε ^ 2 := (by norm_num : (0 : ℝ) < 7 / 8).trans
    (broad_numerator_pos h0 h1)
  rw [broadScale, Real.sq_sqrt (div_nonneg hn.le h0.le), mul_div_cancel₀ _ h0.ne']
  ring

theorem broadScale_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    broadScale ε < Real.sqrt (1 / ε) := by
  unfold broadScale
  exact Real.sqrt_lt_sqrt (div_nonneg ((broad_numerator_pos h0 h1).le.trans'
    (by norm_num : (0 : ℝ) ≤ 7/8)) h0.le)
    (div_lt_div_of_pos_right (by nlinarith [mul_pos (show 0 < 1 - ε by linarith) (sq_pos_of_pos h0)]) h0)

theorem twoScale_mean_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (1 - ε) * ε + ε * broadScale ε < ε + Real.sqrt ε := by
  have hnarrow : (1 - ε) * ε ≤ ε := by nlinarith [sq_nonneg ε]
  have hbroad := mul_lt_mul_of_pos_left (broadScale_lt h0 h1) h0
  have he : ε * Real.sqrt (1 / ε) = Real.sqrt ε := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, mul_one_div]
    apply (div_eq_iff (Real.sqrt_pos.2 h0).ne').mpr
    rw [← pow_two, Real.sq_sqrt h0.le]
  rw [he] at hbroad
  linarith

/-- The log-scale term in the one-dimensional Gaussian KL lower bound. -/
theorem twoScale_neg_mean_log_gt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (1 - 3 * ε / 2) * Real.log (1 / ε) <
      -((1 - ε) * Real.log ε + ε * Real.log (broadScale ε)) := by
  have hb0 : 0 < broadScale ε := Real.sqrt_pos.mpr (div_pos
    ((by norm_num : (0 : ℝ) < 7 / 8).trans (broad_numerator_pos h0 h1)) h0)
  have hlog := Real.log_lt_log hb0 (broadScale_lt h0 h1)
  rw [Real.log_sqrt (by positivity)] at hlog
  have he : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  nlinarith [mul_lt_mul_of_pos_left hlog h0]

/-- The label-information term is at most `(C-1) H₂(ε)` once projection
data processing and the binary-label entropy bound are inserted. -/
theorem scale_label_deficit_le {J : Type*} [Fintype J]
    (c I : J → ℝ) {total ε : ℝ} (hc : ∀ j, 0 ≤ c j) (hI : ∀ j, I j ≤ total)
    (hC : 1 ≤ ∑ j, c j) (hentropy : total ≤ Real.binEntropy ε) :
    (∑ j, c j * I j) - total ≤ ((∑ j, c j) - 1) * Real.binEntropy ε := by
  calc
    _ ≤ (∑ j, c j * total) - total :=
      sub_le_sub_right (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hI j) (hc j))) _
    _ = ((∑ j, c j) - 1) * total := by rw [← Finset.sum_mul, sub_mul, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hentropy (sub_nonneg.mpr hC)

theorem binEntropy_tendsto_right_zero :
    Tendsto Real.binEntropy (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousWithinAt Real.binEntropy (Ioi (0 : ℝ)) 0 :=
    Real.binEntropy_continuous.continuousAt.continuousWithinAt
  simpa only [ContinuousWithinAt, Real.binEntropy_zero] using h

/-- The scalar lower bound in the non-commuting KL collapse diverges
along the positive approach to zero. -/
theorem twoScale_kl_lower_tendsto_atTop :
    Tendsto (fun ε : ℝ => (1 - 3 * ε / 2) * Real.log (1 / ε) - Real.binEntropy ε)
      (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div, Real.log_inv] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have h₁ := hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have h₂ := tendsto_atTop_add_const_right _ (-1 : ℝ) h₁
  refine tendsto_atTop_mono' _ ?_ h₂
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Real.binEntropy ε < 1 :=
    binEntropy_tendsto_right_zero.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hε₀, hε₁, hb] with ε he₀ he₁ hE
  have hl : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div he₀).mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_right (show (1/4 : ℝ) ≤ 1 - 3 * ε / 2 by linarith) hl
  linarith

/-- The positive numerical constant used in the commuting Wasserstein bound. -/
theorem commuting_transport_margin : (301 / 1000 : ℝ) < Real.sqrt (1 - 2 / Real.pi) / 2 := by
  have hq : 2 / Real.pi < 1 - (301 / 500 : ℝ)^2 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_d4])
  have h := Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (301 / 500 : ℝ)^2)
    (by linarith : (301 / 500 : ℝ)^2 < 1 - 2 / Real.pi)
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (301 / 500 : ℝ))] at h
  linarith

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
