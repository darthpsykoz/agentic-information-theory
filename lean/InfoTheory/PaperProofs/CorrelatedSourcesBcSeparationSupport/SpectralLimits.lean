import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SpectralNumerics

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open Filter
open scoped Topology

private theorem normalizedLog_tendsto {f : ℝ → ℝ} {a K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ q in atTop, q ^ a ≤ f q ∧ f q ≤ K * q ^ a) :
    Tendsto (fun q => Real.log (f q) / Real.log q) atTop (𝓝 a) := by
  have herror : Tendsto (fun q => Real.log K / Real.log q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hupper : Tendsto (fun q => a + Real.log K / Real.log q) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add herror
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with q hq hq'
    have hpos : 0 < q := by linarith
    apply (le_div_iff₀ (Real.log_pos hq')).mpr
    rw [← Real.log_rpow hpos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hpos _) hq.1
  · filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with q hq hq'
    have hpos : 0 < q := by linarith
    have hpower : 0 < q ^ a := Real.rpow_pos_of_pos hpos _
    apply (div_le_iff₀ (Real.log_pos hq')).mpr
    have hb := Real.log_le_log (hpower.trans_le hq.1) hq.2
    rw [Real.log_mul hK.ne' hpower.ne', Real.log_rpow hpos] at hb
    rwa [add_mul, div_mul_cancel₀ _ (Real.log_pos hq').ne', add_comm]

private theorem normalizedLog_planeOrder :
    Tendsto (fun q => Real.log (planeOrder q) / Real.log q) atTop (𝓝 2) := by
  apply normalizedLog_tendsto (K := 3) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  rw [show q ^ (2 : ℝ) = q ^ (2 : ℕ) from Real.rpow_natCast q 2]
  unfold planeOrder
  have h := mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)
  constructor <;> nlinarith

private theorem normalizedLog_planeEdges :
    Tendsto (fun q => Real.log (planeOrder q * (q + 1)) / Real.log q) atTop (𝓝 3) := by
  apply normalizedLog_tendsto (K := 6) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  have h₀ : 0 ≤ q := by linarith
  have hsq : q^2 ≤ planeOrder q := by unfold planeOrder; linarith
  have hsqu : planeOrder q ≤ 3 * q^2 := by
    unfold planeOrder
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hq)]
  rw [show q ^ (3 : ℝ) = q ^ (3 : ℕ) from Real.rpow_natCast q 3, pow_succ]
  have hM₀ : 0 ≤ planeOrder q := (sq_nonneg q).trans hsq
  constructor
  · exact mul_le_mul hsq (by linarith) h₀ hM₀
  · calc
      planeOrder q * (q + 1) ≤ (3 * q^2) * (2 * q) :=
        mul_le_mul hsqu (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

/-- Bounds on the term in the projective-plane entropy estimate for the
coefficients used in the asymptotic theorem. -/
theorem spectralTerm_bounds {q c : ℝ} (hq : 1 ≤ q) (hc : 2 / 3 ≤ c) :
    q ^ (1 - c) ≤ spectralTerm q c ∧ spectralTerm q c ≤ 3 * q ^ (1 - c) := by
  have hq₀ : 0 < q := by linarith
  have hM : q ^ (2 : ℕ) ≤ planeOrder q := by unfold planeOrder; linarith
  have hneg : 1 - 2 * c ≤ 0 := by linarith
  have hM₀ : 0 < planeOrder q := (pow_pos hq₀ 2).trans_le hM
  have hterm : (q + 1) * planeOrder q ^ (1 - 2 * c) ≤ 2 * q ^ (1 - c) := by
    calc
      (q + 1) * planeOrder q ^ (1 - 2 * c) ≤
          (2 * q) * (q ^ (2 : ℕ)) ^ (1 - 2 * c) :=
        mul_le_mul (by linarith)
          (Real.rpow_le_rpow_of_nonpos (pow_pos hq₀ 2) hM hneg)
          (Real.rpow_nonneg hM₀.le _) (by positivity)
      _ = 2 * q ^ (3 - 4 * c) := by
        rw [← Real.rpow_natCast_mul hq₀.le 2, mul_assoc]
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hq₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
        (by norm_num)
  unfold spectralTerm
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (by linarith) (Real.rpow_nonneg hM₀.le _))
  · linarith

private theorem normalizedLog_spectralTerm (c : ℝ) (hc : 2 / 3 ≤ c) :
    Tendsto (fun q => Real.log (spectralTerm q c) / Real.log q) atTop (𝓝 (1 - c)) := by
  apply normalizedLog_tendsto (K := 3) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  exact spectralTerm_bounds hq hc

/-- The closed-form spectral expression at `λ = 1/2` tends to `13/16`. -/
theorem tendsto_spectralBound_half :
    Tendsto (fun q => spectralBound q (1 / 2)) atTop (𝓝 (13 / 16)) := by
  have hN := (normalizedLog_planeOrder.const_mul (3 / 2)).add
    (normalizedLog_spectralTerm (3 / 4) (by norm_num))
  have hD := (normalizedLog_planeEdges.sub
    (normalizedLog_spectralTerm (2 / 3) le_rfl)).const_mul (3 / 2)
  have hND := hN.div hD (by norm_num)
  norm_num at hND
  apply hND.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have hl := (Real.log_pos hq).ne'
  unfold spectralBound spectralDenominator
  have h₁ : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [h₁]
  have h₂ : (3 : ℝ) / 2 / 2 = 3 / 4 := by norm_num
  have h₃ : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  rw [h₂, h₃]
  simp only [Pi.div_apply, ← mul_div_assoc, ← add_div, ← sub_div]
  rw [div_div_div_cancel_right₀ hl]

/-- A positive denominator and an explicit logarithmic remainder in the
scalar projective-plane upper bound at `λ = 1/2`. -/
theorem spectralBound_half_remainder {q : ℝ} (hq : 2 ≤ q) :
    0 < spectralDenominator q (1/2) ∧
      spectralBound q (1/2) ≤ 13/16 + ((119/32) * Real.log 3) / Real.log q := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  let L := Real.log q
  let A := Real.log 3
  have hL : 0 < L := Real.log_pos (by linarith)
  have hA : 0 ≤ A := Real.log_nonneg (by norm_num)
  have hqM : q^2 ≤ planeOrder q := by unfold planeOrder; linarith
  have hM : 0 < planeOrder q := (sq_pos_of_pos hq₀).trans_le hqM
  have hA_L : A ≤ 2 * L := by
    have h := Real.log_le_log (show (0 : ℝ) < 3 by norm_num) (show 3 ≤ q^2 by
      nlinarith [mul_nonneg hq₀.le (sub_nonneg.mpr hq)])
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hMupper : Real.log (planeOrder q) ≤ 2*L + A := by
    have h := Real.log_le_log hM (show planeOrder q ≤ 3*q^2 by
      unfold planeOrder
      nlinarith [mul_nonneg hq₀.le (sub_nonneg.mpr hq₁)])
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hq₀.ne'), Real.log_pow, Nat.cast_ofNat] at h
    change _ ≤ A + 2 * L at h
    linarith
  have heLower : 3*L ≤ Real.log (planeOrder q * (q+1)) := by
    have h := Real.log_le_log (pow_pos hq₀ 3) (show q^3 ≤ planeOrder q * (q+1) by
      calc q^3 = q^2*q := by ring
           _ ≤ _ := mul_le_mul hqM (by linarith) hq₀.le hM.le)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hterm (c : ℝ) (hc : 2/3 ≤ c) : Real.log (spectralTerm q c) ≤ (1-c)*L + A := by
    have hp := (Real.rpow_pos_of_pos hq₀ (1-c)).trans_le (spectralTerm_bounds hq₁ hc).1
    have h := Real.log_le_log hp (spectralTerm_bounds hq₁ hc).2
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq₀ _).ne', Real.log_rpow hq₀] at h
    change _ ≤ A + (1-c)*L at h
    linarith
  let D := spectralDenominator q (1/2)
  let N := (1 + 1/2) * Real.log (planeOrder q) +
    Real.log (spectralTerm q ((1 + 1/2) / 2))
  have hD : 4*L - (3/2)*A ≤ D := by
    dsimp only [D, spectralDenominator]
    norm_num
    linarith [hterm (2/3) le_rfl]
  have hN : N ≤ (13/4)*L + (5/2)*A := by
    dsimp only [N]
    norm_num
    linarith [hterm (3/4) (by norm_num)]
  have hLD : L ≤ D := by linarith
  have hDpos : 0 < D := hL.trans_le hLD
  have hrem : 0 ≤ ((119/32)*A) / L := by positivity
  refine ⟨hDpos, (div_le_iff₀ hDpos).mpr ?_⟩
  change N ≤ (13/16 + ((119/32)*A) / L) * D
  have hmul := mul_le_mul_of_nonneg_left hLD hrem
  rw [div_mul_cancel₀ _ hL.ne'] at hmul
  linarith

/-- The separation ratio attainable by the two-use affine code and the fixed
trivial Gray–Wyner weights `(1,6,6)/13`. -/
noncomputable def affineSeparationLower (q : ℝ) : ℝ :=
  min (((3/2) * Real.log q) / ((12/13) * Real.log (planeOrder q)))
    (((1/2) * Real.log q) / ((Real.log (planeOrder q) + 6 * Real.log (q+1)) / 13))

private theorem normalizedLog_planeDegree :
    Tendsto (fun q => Real.log (q+1) / Real.log q) atTop (𝓝 1) := by
  apply normalizedLog_tendsto (K := 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  rw [Real.rpow_one]
  constructor <;> linarith

/-- The ratio of the actual affine construction approaches `13/16`. -/
theorem tendsto_affineSeparationLower :
    Tendsto affineSeparationLower atTop (𝓝 (13/16)) := by
  have h₁ := tendsto_const_nhds (x := (3/2 : ℝ)) |>.div
    (normalizedLog_planeOrder.const_mul (12/13)) (by norm_num)
  have h₂ := tendsto_const_nhds (x := (1/2 : ℝ)) |>.div
    ((normalizedLog_planeOrder.add (normalizedLog_planeDegree.const_mul 6)).div_const 13)
    (by norm_num)
  have h := h₁.min h₂
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have hl := (Real.log_pos hq).ne'
  unfold affineSeparationLower
  congr 1
  · rw [← mul_div_assoc, div_div_eq_mul_div]
  · rw [← mul_div_assoc, ← add_div]
    field_simp

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
