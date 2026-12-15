import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPeriodizedMeasure

/-! The integrated lower tail of the interpolated compact moments. -/

open Filter MeasureTheory Real Set VectorMeasure
open scoped ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem hat_zero_of_distance {k v : ℝ} (h : 1 ≤ |v-k|) : bernsteinGridHat k v = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private theorem hat_mem_Icc (k v : ℝ) : bernsteinGridHat k v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) zero_le_one⟩

private def bernsteinHighIndex (d : ℕ) : ℕ ≃ {k : ℤ // (d : ℤ)+1 ≤ k} where
  toFun j := ⟨(d : ℤ)+j+1, by omega⟩
  invFun k := (k.val-(d : ℤ)-1).toNat
  left_inv j := by change ((d : ℤ)+(j : ℤ)+1-d-1).toNat = j; omega
  right_inv k := by
    apply Subtype.ext
    change (d : ℤ)+((k.val-(d : ℤ)-1).toNat : ℤ)+1 = k.val
    rw [Int.toNat_of_nonneg (by have := k.property; omega)]
    omega

/-- The signed lift inherits the actual unit cosine gap from degree-`d` annihilation. -/
theorem bernsteinPeriodizedSigned_gap {d : ℕ} (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hzero : ∀ k : ℤ, k.natAbs ≤ d → bernsteinCosineMoment μ k = bernsteinCosineMoment ν k) :
    ∀ s ∈ Icc (-1 : ℝ) 1,
      realSignedCosineTransform (signedRadiusMeasure (bernsteinPeriodizedSigned d μ ν)) s = 0 := by
  intro s hs
  rw [bernsteinPeriodizedSigned_cosine]
  have h (k : ℤ) :
      bernsteinGridHat (k : ℝ) ((d : ℝ)*s)*
        (bernsteinCosineMoment μ k-bernsteinCosineMoment ν k) = 0 := by
    by_cases hk : k.natAbs ≤ d
    · rw [hzero k hk,sub_self,mul_zero]
    · have hd : (d : ℝ) ≤ |(k : ℝ)|-1 := by
        have hn : d+1 ≤ k.natAbs := by omega
        have ht : (d : ℤ)+1 ≤ |k| := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hn
        have ht' : (d : ℝ)+1 ≤ |(k : ℝ)| := by exact_mod_cast ht
        linarith
      have hsd : |(d : ℝ)*s| ≤ d := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_le.mpr hs)
      have hdist := abs_sub_abs_le_abs_sub (k : ℝ) ((d : ℝ)*s)
      rw [abs_sub_comm] at hdist
      rw [hat_zero_of_distance (show 1 ≤ |(d : ℝ)*s-(k : ℝ)| by linarith), zero_mul]
  simp only [h,tsum_zero]

private theorem bernsteinPeriodizedSigned_tail_modes {d : ℕ} (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hzero : ∀ k : ℤ, k.natAbs ≤ d → bernsteinCosineMoment μ k = bernsteinCosineMoment ν k)
    {s : ℝ} (hs : 1 < s) :
    realSignedCosineTransform (signedRadiusMeasure (bernsteinPeriodizedSigned d μ ν)) s =
      ∑' j : ℕ, bernsteinGridHat ((d : ℝ)+j+1) ((d : ℝ)*s)*
        (bernsteinCosineMoment μ ((d : ℤ)+j+1)-bernsteinCosineMoment ν ((d : ℤ)+j+1)) := by
  rw [bernsteinPeriodizedSigned_cosine]
  let f (k : ℤ) := bernsteinGridHat (k : ℝ) ((d : ℝ)*s)*(bernsteinCosineMoment μ k-bernsteinCosineMoment ν k)
  have hz : Function.support f ⊆ {k : ℤ | (d : ℤ)+1 ≤ k} := by
    intro k hk
    by_contra hn
    apply hk
    by_cases h' : k.natAbs ≤ d
    · simp [f,hzero k h']
    · have hk' : k ≤ -(d : ℤ)-1 := by
        have hz : k ≤ (d : ℤ) := by change ¬ ((d : ℤ)+1 ≤ k) at hn; omega
        by_contra hkn
        apply h'
        have habs : |k| ≤ (d : ℤ) := abs_le.mpr ⟨by omega,hz⟩
        rw [Int.abs_eq_natAbs] at habs
        exact_mod_cast habs
      have hk'' : (k : ℝ) ≤ -(d : ℝ)-1 := by exact_mod_cast hk'
      have hds : (d : ℝ) ≤ (d : ℝ)*s := le_mul_of_one_le_right (Nat.cast_nonneg _) hs.le
      have he : 1 ≤ |(d : ℝ)*s-(k : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      unfold f
      rw [hat_zero_of_distance he,zero_mul]
  rw [← tsum_subtype_eq_of_support_subset hz]
  refine (Equiv.tsum_eq (bernsteinHighIndex d) (fun k => f k.val)).symm.trans ?_
  congr 1
  funext j
  simp [f,bernsteinHighIndex]

private theorem bernsteinCosineMoment_abs_bound (μ : Measure BernsteinInterval)
    [IsFiniteMeasure μ] (k : ℤ) : |bernsteinCosineMoment μ k| ≤ μ.real univ := by
  unfold bernsteinCosineMoment
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x : BernsteinInterval => cos ((k : ℝ)*arccos (1-2*(x : ℝ))))
    (Eventually.of_forall fun x : BernsteinInterval => by
      simp only [Real.norm_eq_abs]
      exact abs_cos_le_one ((k : ℝ)*arccos (1-2*(x : ℝ)))))

/-- The exact inverse-cube integral of the interpolated high cosine moments. -/
theorem bernsteinPeriodizedSigned_tail {d : ℕ} (hd : 1 ≤ d)
    (μ ν : Measure BernsteinInterval) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hbudget : μ univ + ν univ ≤ 1)
    (hzero : ∀ k : ℤ, k.natAbs ≤ d → bernsteinCosineMoment μ k = bernsteinCosineMoment ν k) :
    realCosineTail (signedRadiusMeasure (bernsteinPeriodizedSigned d μ ν)) 1 =
      (d : ℝ)^2 * ∑' j : ℕ,
        (bernsteinCosineMoment μ ((d : ℤ)+j+1)-bernsteinCosineMoment ν ((d : ℤ)+j+1)) /
          (((d : ℝ)+j+1)*(((d : ℝ)+j+1)^2-1)) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let k (j : ℕ) : ℝ := (d : ℝ)+j+1
  let m (j : ℕ) := bernsteinCosineMoment μ ((d : ℤ)+j+1)-bernsteinCosineMoment ν ((d : ℤ)+j+1)
  let a (j : ℕ) := 1/(k j*((k j)^2-1))
  let H (j : ℕ) (s : ℝ) := bernsteinGridHat (k j) ((d : ℝ)*s)/s^3
  let F (j : ℕ) (s : ℝ) := m j*H j s
  have hm (j : ℕ) : |m j| ≤ 1 := by
    apply (abs_sub _ _).trans
    apply (add_le_add (bernsteinCosineMoment_abs_bound μ _) (bernsteinCosineMoment_abs_bound ν _)).trans
    have h := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hbudget
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h
  have hHi (j : ℕ) : Integrable (H j) μ₁ := by
    have hI := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one)
    have hM : Measurable (H j) := by
      unfold H bernsteinGridHat
      fun_prop
    apply hI.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with s hs
    have h := hat_mem_Icc (k j) ((d : ℝ)*s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    change ‖bernsteinGridHat (k j) ((d : ℝ)*s)/s^3‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg h.1 (pow_nonneg hs0.le _)), Real.rpow_neg hs0.le,
      Real.rpow_ofNat, ← one_div]
    exact div_le_div_of_nonneg_right h.2 (pow_nonneg hs0.le _)
  have hFi (j : ℕ) : Integrable (F j) μ₁ := (hHi j).const_mul _
  have hHa (j : ℕ) : (∫ s, H j s ∂μ₁) = (d : ℝ)^2*a j := by
    have hj : d+1 ≤ d+j+1 := by omega
    convert bernstein_hat_weight hd hj using 1
    · simp only [H,k,bernsteinGridHat]
      push_cast
      rfl
    · unfold a k
      push_cast
      ring
  have ha : Summable a := by
    by_contra hn
    have h : (∑' j, a j) = 1/(2*(d : ℝ)*((d : ℝ)+1)) := bernstein_weight_tail hd
    rw [tsum_eq_zero_of_not_summable hn] at h
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact (show 0 < 1/(2*(d : ℝ)*((d : ℝ)+1)) by positivity).ne h
  have hFS : Summable (fun j => ∫ s, ‖F j s‖ ∂μ₁) := by
    apply (ha.mul_left ((d : ℝ)^2)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro j
    have he : (∫ s, ‖F j s‖ ∂μ₁) = |m j| * ((d : ℝ)^2*a j) := by
      calc
        _ = ∫ s, |m j| * H j s ∂μ₁ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with s hs
          have h := hat_mem_Icc (k j) ((d : ℝ)*s)
          change ‖m j*H j s‖ = _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg h.1 (pow_nonneg (zero_lt_one.trans hs).le _))]
        _ = _ := by rw [MeasureTheory.integral_const_mul,hHa]
    rw [he]
    have hnonneg : 0 ≤ (∫ s, H j s ∂μ₁) := by
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with s hs
      exact div_nonneg (hat_mem_Icc _ _).1 (pow_nonneg (zero_lt_one.trans hs).le _)
    rw [hHa j] at hnonneg
    exact mul_le_of_le_one_left hnonneg (hm j)
  have he : realCosineTail (signedRadiusMeasure (bernsteinPeriodizedSigned d μ ν)) 1 =
      ∫ s, ∑' j : ℕ, F j s ∂μ₁ := by
    unfold realCosineTail
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with s hs
    rw [bernsteinPeriodizedSigned_tail_modes μ ν hzero hs, Real.rpow_neg (zero_lt_one.trans hs).le,
      Real.rpow_ofNat, ← tsum_mul_right]
    congr 1
    funext j
    unfold F H m k
    ring
  rw [he, ← MeasureTheory.integral_tsum_of_summable_integral_norm hFi hFS, ← tsum_mul_left]
  congr 1
  funext j
  change (∫ s, m j*H j s ∂μ₁) = _
  rw [MeasureTheory.integral_const_mul, hHa]
  dsimp [a,k,m]
  ring

run_cmd do
  for declaration in #[``bernsteinPeriodizedSigned_gap, ``bernsteinPeriodizedSigned_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
