import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open scoped BigOperators

noncomputable def planeOrder (q : ℝ) : ℝ := q^2 + q + 1

/-- Argument of the logarithm in the spectral entropy estimate. -/
noncomputable def spectralTerm (q c : ℝ) : ℝ :=
  (q + 1) * (planeOrder q) ^ (1 - 2 * c) + q ^ (1 - c)

noncomputable def spectralDenominator (q l : ℝ) : ℝ :=
  (1 + l) * (Real.log (planeOrder q * (q + 1)) -
    Real.log (spectralTerm q (1 / (1 + l))))

/-- Scalar upper bound of Claim 5. The change from base two to natural logs cancels. -/
noncomputable def spectralBound (q l : ℝ) : ℝ :=
  ((1 + l) * Real.log (planeOrder q) + Real.log (spectralTerm q ((1 + l) / 2))) /
    spectralDenominator q l

private theorem rpow_lt_of_pow_lt {x y a : ℝ} {n : ℕ} {k : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (he : a * n = k)
    (h : x ^ k < y ^ n) : x ^ a < y := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx.le _) hy.le
    (show (0 : ℝ) < n by exact_mod_cast hn)).mp
  rwa [← Real.rpow_mul hx.le, he, Real.rpow_intCast, Real.rpow_natCast]

private noncomputable def logSeries (y : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 10, y ^ (2 * i + 1) / (2 * i + 1)

private noncomputable def logRemainder (y : ℝ) : ℝ :=
  2 * y ^ 21 / (1 - y^2)

private theorem logScaled {x y : ℝ} (k : ℕ) (hy : 1 ≤ y) (hxy : x = (2 : ℝ)^k * y) :
    k * (0.6931471803 : ℝ) + logSeries ((y - 1) / (y + 1)) ≤ Real.log x ∧
    Real.log x ≤ k * (0.6931471808 : ℝ) +
      logSeries ((y - 1) / (y + 1)) + logRemainder ((y - 1) / (y + 1)) := by
  let z := (y - 1) / (y + 1)
  have h₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have h₁ : z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hz : (1 + z) / (1 - z) = y := by
    dsimp [z]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div h₀ h₁ 10
  have hupp := Real.log_div_le_sum_range_add h₀ h₁ 10
  rw [hz] at hlow hupp
  rw [hxy, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  constructor
  · have h := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0 : ℝ) ≤ k by positivity)
    change k * (0.6931471803 : ℝ) + logSeries z ≤ _
    unfold logSeries
    linarith
  · dsimp [logSeries, logRemainder] at *
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0 : ℝ) ≤ k by positivity)
    rw [mul_div_assoc 2 (z ^ 21)] at *
    linarith

private theorem finishCertificate {q l K A B M E : ℝ} (hl : 0 < 1 + l) (hK : 0 < K)
    (hM : Real.log (planeOrder q) ≤ M) (hE : E ≤ Real.log (planeOrder q * (q + 1)))
    (hA : Real.log (spectralTerm q ((1 + l) / 2)) ≤ A)
    (hB : Real.log (spectralTerm q (1 / (1 + l))) ≤ B)
    (hden : B < E) (hcheck : (1 + l) * M + A < K * ((1 + l) * (E - B))) :
    0 < spectralDenominator q l ∧ spectralBound q l < K := by
  have hd : (1 + l) * (E - B) ≤ spectralDenominator q l := by
    apply mul_le_mul_of_nonneg_left _ hl.le
    linarith
  have hpos := (mul_pos hl (sub_pos.mpr hden)).trans_le hd
  refine ⟨hpos, (div_lt_iff₀ hpos).mpr ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hM hl.le) hA).trans_lt
    (hcheck.trans_le (mul_le_mul_of_nonneg_left hd hK.le))

/-- The outward-rounded Table II spectral bound at order 7, with interpolation parameter 1 / 2. -/
theorem spectralTableUpper_seven :
    0 < spectralDenominator 7 (1 / 2) ∧ spectralBound 7 (1 / 2) ≤ 992301 / 10^6 := by
  have h1 : (57 : ℝ) ^ (-1 / 2 : ℝ) < 13245323570651 / 10^14 :=
    rpow_lt_of_pow_lt (n := 2) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (7 : ℝ) ^ (1 / 4 : ℝ) < 162657656169779 / 10^14 :=
    rpow_lt_of_pow_lt (n := 4) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3 : (57 : ℝ) ^ (-1 / 3 : ℝ) < 25984142030595 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h4 : (7 : ℝ) ^ (1 / 3 : ℝ) < 191293118277239 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA : spectralTerm 7 ((1 + 1 / 2) / 2) ≤ 268620244734987 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 7 (1 / (1 + 1 / 2)) ≤ 399166254521999 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 57 / 1) (y := 57 / 32) 5
    (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 456 / 1) (y := 456 / 256) 8
    (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 268620244734987 / 100000000000000) (y := 268620244734987 / 200000000000000) 1
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 399166254521999 / 100000000000000) (y := 399166254521999 / 200000000000000) 1
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  have h : 0 < spectralDenominator 7 (1 / 2) ∧ spectralBound 7 (1 / 2) < 992301 / 10^6 := by
    refine finishCertificate (M := 4.04305128) (E := 6.12249279) (A := 0.98812848) (B := 1.38420784)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    · norm_num [planeOrder]
      linarith
    · norm_num [planeOrder]
      linarith
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hA).trans (by linarith)
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hB).trans (by linarith)
  exact ⟨h.1, h.2.le⟩

/-- The outward-rounded Table II spectral bound at order 128, with interpolation parameter 1 / 2. -/
theorem spectralTableUpper_128_half :
    0 < spectralDenominator 128 (1 / 2) ∧ spectralBound 128 (1 / 2) ≤ 872421 / 10^6 := by
  have h1 : (16513 : ℝ) ^ (-1 / 2 : ℝ) < 778192443862 / 10^14 :=
    rpow_lt_of_pow_lt (n := 2) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (128 : ℝ) ^ (1 / 4 : ℝ) < 336358566101486 / 10^14 :=
    rpow_lt_of_pow_lt (n := 4) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3 : (16513 : ℝ) ^ (-1 / 3 : ℝ) < 3926973823640 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h4 : (128 : ℝ) ^ (1 / 3 : ℝ) < 503968419957950 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA : spectralTerm 128 ((1 + 1 / 2) / 2) ≤ 436745391359684 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 128 (1 / (1 + 1 / 2)) ≤ 1010548043207510 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 16513 / 1) (y := 16513 / 16384) 14
    (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 2130177 / 1) (y := 2130177 / 2097152) 21
    (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 436745391359684 / 100000000000000) (y := 436745391359684 / 400000000000000) 2
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 1010548043207510 / 100000000000000) (y := 1010548043207510 / 800000000000000) 3
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  have h : 0 < spectralDenominator 128 (1 / 2) ∧ spectralBound 128 (1 / 2) < 872421 / 10^6 := by
    refine finishCertificate (M := 9.71190324) (E := 14.57171562) (A := 1.47418023) (B := 2.31307791)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    · norm_num [planeOrder]
      linarith
    · norm_num [planeOrder]
      linarith
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hA).trans (by linarith)
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hB).trans (by linarith)
  exact ⟨h.1, h.2.le⟩

/-- The outward-rounded Table II spectral bound at order 128, with interpolation parameter 21 / 50. -/
theorem spectralTableUpper_128 :
    0 < spectralDenominator 128 (21 / 50) ∧ spectralBound 128 (21 / 50) ≤ 867977 / 10^6 := by
  have h1 : (16513 : ℝ) ^ (-21 / 50 : ℝ) < 1692439247499 / 10^14 :=
    rpow_lt_of_pow_lt (n := 50) (k := -21) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (128 : ℝ) ^ (29 / 100 : ℝ) < 408404850282878 / 10^14 :=
    rpow_lt_of_pow_lt (n := 100) (k := 29) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3 : (16513 : ℝ) ^ (-29 / 71 : ℝ) < 1893328654703 / 10^14 :=
    rpow_lt_of_pow_lt (n := 71) (k := -29) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h4 : (128 : ℝ) ^ (21 / 71 : ℝ) < 420009667486521 / 10^14 :=
    rpow_lt_of_pow_lt (n := 71) (k := 21) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA : spectralTerm 128 ((1 + 21 / 50) / 2) ≤ 626729513210249 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 128 (1 / (1 + 21 / 50)) ≤ 664249063943208 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 16513 / 1) (y := 16513 / 16384) 14
    (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 2130177 / 1) (y := 2130177 / 2097152) 21
    (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 626729513210249 / 100000000000000) (y := 626729513210249 / 400000000000000) 2
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 664249063943208 / 100000000000000) (y := 664249063943208 / 400000000000000) 2
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  have h : 0 < spectralDenominator 128 (21 / 50) ∧ spectralBound 128 (21 / 50) < 867977 / 10^6 := by
    refine finishCertificate (M := 9.71190324) (E := 14.57171562) (A := 1.83534488) (B := 1.893487)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    · norm_num [planeOrder]
      linarith
    · norm_num [planeOrder]
      linarith
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hA).trans (by linarith)
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hB).trans (by linarith)
  exact ⟨h.1, h.2.le⟩

/-- The outward-rounded Table II spectral bound at order 65536, with interpolation parameter 1 / 2. -/
theorem spectralTableUpper_65536 :
    0 < spectralDenominator 65536 (1 / 2) ∧ spectralBound 65536 (1 / 2) ≤ 833400 / 10^6 := by
  have h1 : (4295032833 : ℝ) ^ (-1 / 2 : ℝ) < 1525867265 / 10^14 :=
    rpow_lt_of_pow_lt (n := 2) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (65536 : ℝ) ^ (1 / 4 : ℝ) < 1600000000000001 / 10^14 :=
    rpow_lt_of_pow_lt (n := 4) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h3 : (4295032833 : ℝ) ^ (-1 / 3 : ℝ) < 61519269609 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h4 : (65536 : ℝ) ^ (1 / 3 : ℝ) < 4031747359663595 / 10^14 :=
    rpow_lt_of_pow_lt (n := 3) (k := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA : spectralTerm 65536 ((1 + 1 / 2) / 2) ≤ 1700000762946306 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have hB : spectralTerm 65536 (1 / (1 + 1 / 2)) ≤ 8063535732028628 / 10^14 := by
    norm_num [spectralTerm, planeOrder]
    linarith
  have M := (logScaled (x := 4295032833 / 1) (y := 4295032833 / 4294967296) 32
    (by norm_num) (by norm_num)).2
  have E := (logScaled (x := 281483566776321 / 1) (y := 281483566776321 / 281474976710656) 48
    (by norm_num) (by norm_num)).1
  have A := (logScaled (x := 1700000762946306 / 100000000000000) (y := 1700000762946306 / 1600000000000000) 4
    (by norm_num) (by norm_num)).2
  have B := (logScaled (x := 8063535732028628 / 100000000000000) (y := 8063535732028628 / 6400000000000000) 6
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E A B
  have h : 0 < spectralDenominator 65536 (1 / 2) ∧ spectralBound 65536 (1 / 2) < 833400 / 10^6 := by
    refine finishCertificate (M := 22.18072505) (E := 33.27109517) (A := 2.83321381) (B := 4.38993724)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    · norm_num [planeOrder]
      linarith
    · norm_num [planeOrder]
      linarith
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hA).trans (by linarith)
    · exact (Real.log_le_log (by unfold spectralTerm planeOrder; positivity) hB).trans (by linarith)
  exact ⟨h.1, h.2.le⟩

/-- The entropy exponent of the uniform edge distribution in the projective plane. -/
noncomputable def planeEntropyExponent (q : ℝ) : ℝ :=
  Real.log (planeOrder q * (q + 1)) / Real.log (planeOrder q)

private theorem finishLowerCertificate {q t K M E : ℝ}
    (hM : M ≤ Real.log (planeOrder q)) (hMp : 0 < M)
    (hE : Real.log (planeOrder q * (q + 1)) ≤ E) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hEt : E ≤ t * M) (hK : K ≤ (t ^ 2 - 4 * t + 7) / 4) :
    K ≤ separationCurve (planeEntropyExponent q) := by
  have h : planeEntropyExponent q ≤ t := (div_le_iff₀ (hMp.trans_le hM)).mpr
    (hE.trans (hEt.trans (mul_le_mul_of_nonneg_left hM ht)))
  have hdiff := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 4 - t - planeEntropyExponent q by linarith)
  exact hK.trans ((show (t ^ 2 - 4 * t + 7) / 4 ≤
    ((planeEntropyExponent q) ^ 2 - 4 * planeEntropyExponent q + 7) / 4 by
    nlinarith only [hdiff]).trans (le_max_right _ _))

/-- The outward-rounded Table II lower companion bound at order 7. -/
theorem spectralTableLower_seven : 808970 / 10^6 ≤ separationCurve (planeEntropyExponent 7) := by
  have M := (logScaled (x := 57 / 1) (y := 57 / 32) 5
    (by norm_num) (by norm_num)).1
  have E := (logScaled (x := 456 / 1) (y := 456 / 256) 8
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E
  refine finishLowerCertificate (t := 1.51432483) (M := 4.04305125) (E := 6.12249282)
    ?_ (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [planeOrder]
    linarith
  · norm_num [planeOrder]
    linarith

/-- The outward-rounded Table II lower companion bound at order 128. -/
theorem spectralTableLower_128 : 812400 / 10^6 ≤ separationCurve (planeEntropyExponent 128) := by
  have M := (logScaled (x := 16513 / 1) (y := 16513 / 16384) 14
    (by norm_num) (by norm_num)).1
  have E := (logScaled (x := 2130177 / 1) (y := 2130177 / 2097152) 21
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E
  refine finishLowerCertificate (t := 1.50039755) (M := 9.71190321) (E := 14.57171565)
    ?_ (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [planeOrder]
    linarith
  · norm_num [planeOrder]
    linarith

/-- The outward-rounded Table II lower companion bound at order 65536. -/
theorem spectralTableLower_65536 : 812499 / 10^6 ≤ separationCurve (planeEntropyExponent 65536) := by
  have M := (logScaled (x := 4295032833 / 1) (y := 4295032833 / 4294967296) 32
    (by norm_num) (by norm_num)).1
  have E := (logScaled (x := 281483566776321 / 1) (y := 281483566776321 / 281474976710656) 48
    (by norm_num) (by norm_num)).2
  norm_num [logSeries, logRemainder, Finset.sum_range_succ] at M E
  refine finishLowerCertificate (t := 1.50000036) (M := 22.18072502) (E := 33.2710952)
    ?_ (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [planeOrder]
    linarith
  · norm_num [planeOrder]
    linarith

/-- A rounder bound at order seven, implied by the Table II certificate. -/
theorem spectralCertificate_seven :
    0 < spectralDenominator 7 (1 / 2) ∧ spectralBound 7 (1 / 2) < 9924 / 10000 :=
  ⟨spectralTableUpper_seven.1, spectralTableUpper_seven.2.trans_lt (by norm_num)⟩

/-- A rounder bound at order 128, implied by the Table II certificate. -/
theorem spectralCertificate_128 :
    0 < spectralDenominator 128 (21 / 50) ∧ spectralBound 128 (21 / 50) < 8680 / 10000 :=
  ⟨spectralTableUpper_128.1, spectralTableUpper_128.2.trans_lt (by norm_num)⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
