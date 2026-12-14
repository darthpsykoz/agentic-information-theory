import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Entropy
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Hubs

/-! The exact entropy envelope and the local curvature estimate in the degree crossover. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Real Set

private theorem entropy_product_bound {M D j : ℝ} (hM : 0 < M) (hj : 0 < j)
    (hjD : j ≤ D) : M * binEntropy (j/M) ≤ sqrt (M*D) * entropyScore (min (D/M) (1/2)) := by
  have hD := hj.trans_le hjD
  rcases le_or_gt (D/M) (1/2:ℝ) with h | h
  · have hp : j/M ≤ D/M := div_le_div_of_nonneg_right hjD hM.le
    have hm := binEntropy_strictMonoOn.monotoneOn
      (show j/M ∈ Icc 0 (2:ℝ)⁻¹ by constructor <;> norm_num at * <;> linarith [div_pos hj hM])
      (show D/M ∈ Icc 0 (2:ℝ)⁻¹ by constructor <;> norm_num at * <;> linarith [div_pos hD hM]) hp
    have hs := sqrt_pos.2 (div_pos hD hM)
    have hr : sqrt (M*D) = M * sqrt (D/M) := by
      rw [sqrt_mul hM.le, sqrt_div hD.le]
      field_simp [sqrt_ne_zero'.2 hM]
      exact sq_sqrt hM.le
    rw [min_eq_left h, entropyScore, hr]
    have he : M * sqrt (D/M) * (binEntropy (D/M) / sqrt (D/M)) = M * binEntropy (D/M) := by
      field_simp [hs.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left hm hM.le
  · have ht : M/2 < D := by
      have hh := (lt_div_iff₀ hM).1 h
      linarith
    have hs0 : 0 < sqrt (1/2:ℝ) := by positivity
    have hb0 : 0 ≤ binEntropy (1/2:ℝ) := (binEntropy_pos (by norm_num) (by norm_num)).le
    have hroot : M * sqrt (1/2:ℝ) ≤ sqrt (M*D) := by
      apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1
      rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hM.le (sub_nonneg.2 ht.le)]
    have hfactor : M * binEntropy (1/2:ℝ) = (M*sqrt (1/2:ℝ)) * entropyScore (1/2) := by
      unfold entropyScore
      field_simp [hs0.ne']
    rw [min_eq_right h.le]
    have hm : binEntropy (j/M) ≤ binEntropy (1/2:ℝ) := by
      rw [show (1/2:ℝ) = 2⁻¹ by norm_num, binEntropy_two_inv]
      exact binEntropy_le_log_two
    calc
      _ ≤ M * binEntropy (1/2:ℝ) := mul_le_mul_of_nonneg_left hm hM.le
      _ = (M*sqrt (1/2:ℝ)) * entropyScore (1/2) := hfactor
      _ ≤ _ := mul_le_mul_of_nonneg_right hroot (div_nonneg hb0 hs0.le)

/-- The manuscript's entropy envelope, with `M` the actual number of potential edges. -/
theorem universalEntropyEnvelope {v D j : ℕ} (hv : 2 ≤ v) (hj : 1 ≤ j)
    (hjD : j ≤ D) (pStar : ℝ) (hp : pStar ∈ Ioo (0:ℝ) 1) :
    let M : ℝ := v.choose 2
    let x := (D:ℝ)/M
    let p := (j:ℝ)/M
    let Λ := sqrt ((D:ℝ)/degreeConstant pStar)
    M*binEntropy p ≤ sqrt (2*M)*Λ * (entropyScore (min x (1/2))/entropyScore pStar) ∧
      sqrt (2*M)*Λ * (entropyScore (min x (1/2))/entropyScore pStar) <
        (v:ℝ)*Λ * (entropyScore (min x (1/2))/entropyScore pStar) := by
  dsimp
  let M : ℝ := v.choose 2
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos hv
  have hj₀ : (0:ℝ) < j := by exact_mod_cast hj
  have hjD' : (j:ℝ) ≤ D := by exact_mod_cast hjD
  have hD := hj₀.trans_le hjD'
  have hp₁ := hp.1
  have hbin := binEntropy_pos hp₁ hp.2
  have hs₁ := sqrt_pos.2 hp₁
  have h2 : 0 < sqrt (2:ℝ) := by positivity
  change M * binEntropy ((j:ℝ)/M) ≤ _ ∧ _
  have hΛ : sqrt ((D:ℝ)/degreeConstant pStar) = sqrt D * binEntropy pStar / (sqrt 2 * sqrt pStar) := by
    rw [degreeConstant, div_div_eq_mul_div, sqrt_div (by positivity), sqrt_mul hD.le,
      sqrt_sq hbin.le, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : sqrt (2*M) * sqrt ((D:ℝ)/degreeConstant pStar) / entropyScore pStar = sqrt (M*D) := by
    rw [hΛ, entropyScore, sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul hM.le]
    field_simp [hs₁.ne', h2.ne', hbin.ne']
  have hcoef : 0 < entropyScore (min ((D:ℝ)/M) (1/2)) / entropyScore pStar := by
    have hmin₀ : 0 < min ((D:ℝ)/M) (1/2) := lt_min (div_pos hD hM) (by norm_num)
    have hmin₁ : min ((D:ℝ)/M) (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
    unfold entropyScore
    exact div_pos (div_pos (binEntropy_pos hmin₀ hmin₁) (sqrt_pos.2 hmin₀)) (div_pos hbin hs₁)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ sqrt (M*D) * entropyScore (min ((D:ℝ)/M) (1/2)) := entropy_product_bound hM hj₀ hjD'
      _ = _ := by rw [← he]; ring
  · have hv' : (2:ℝ) ≤ v := by exact_mod_cast hv
    have hstrict : sqrt (2*M) < (v:ℝ) := by
      apply (sq_lt_sq₀ (sqrt_nonneg _) (by linarith)).1
      rw [sq_sqrt (by positivity)]
      dsimp [M]
      rw [real_choose_two]
      nlinarith
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hstrict (by rw [hΛ]; positivity)) hcoef

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
