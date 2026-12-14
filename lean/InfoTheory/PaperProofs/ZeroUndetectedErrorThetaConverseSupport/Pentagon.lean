import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.GraphEquality
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.StrongConverse
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Numerics

/-! The certified noisy-pentagon upper bound. -/

open scoped BigOperators Classical InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private theorem cycle5_regular (x : ZMod 5) :
    (@Finset.filter (ZMod 5) ((cycleGraph 5).Adj x)
      (fun y => Classical.propDecidable ((cycleGraph 5).Adj x y)) Finset.univ).card = 2 := by
  have h : ∀ x : ZMod 5, (Finset.univ.filter (fun y => decide ((cycleGraph 5).Adj x y) = true)).card = 2 := by
    decide
  convert h x using 2
  ext y
  simp

/-- The noisy pentagon for positive noise below one. -/
noncomputable def pentagonChannel (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    DMC (ZMod 5) (ZMod 5) :=
  graphNoise (cycleGraph 5) 2 cycle5_regular (by decide) ε hε hε₁

/-- The exact theta value on the low-noise branch, including the tangent point. -/
theorem pentagon_thetaCirc_linear {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    thetaCirc (pentagonChannel ε hε (by
      linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))])) =
        (1/2 : ℝ) * log2 5 - ε * log2 ((Real.sqrt 5 + 1) / 2) := by
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hε₁ : ε < 1 := by linarith [one_div_pos.mpr hs]
  have h := cycleGraphNoise_thetaCirc (q := 5) (by decide) hε hε₁
  rw [InfoTheory.Known.lovaszTheta_cycle5] at h
  have hthreshold : ε ≤ 1 - Real.sqrt 5 / 5 := by
    have he : Real.sqrt 5 / 5 = 1 / Real.sqrt 5 := by
      field_simp
      nlinarith
    rwa [he]
  norm_num only [Nat.cast_ofNat] at h
  simp only [hthreshold, if_true] at h
  change thetaCirc (pentagonChannel ε hε hε₁) = _ at h
  rw [h]
  have hφ : (0 : ℝ) < (Real.sqrt 5 + 1) / 2 := by positivity
  have he : (5 - Real.sqrt 5) / 2 = Real.sqrt 5 / ((Real.sqrt 5 + 1) / 2) := by
    field_simp [hφ.ne']
    nlinarith
  unfold log2
  rw [he, Real.log_div hs.ne' hφ.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

/-- The operational converse in the noisy-pentagon linear-decay window. -/
theorem pentagon_capacity_le_linear {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    InfoTheory.Problems.ZeroUndetectedErrorCapacity.zeroUndetectedErrorCapacity
        (pentagonChannel ε hε (by
          linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))])) ≤
      (1/2 : ℝ) * log2 5 - ε * log2 ((Real.sqrt 5 + 1) / 2) :=
  (zeroUndetectedErrorCapacity_le_thetaCirc _).trans_eq (pentagon_thetaCirc_linear hε hsmall)

/-- The graph-noise channel on the pentagon with crossover probability 1/100. -/
noncomputable def noisyPentagon : DMC (ZMod 5) (ZMod 5) :=
  graphNoise (cycleGraph 5) 2 cycle5_regular (by decide) (1/100) (by norm_num) (by norm_num)

theorem noisyPentagon_thetaCirc_lt : thetaCirc noisyPentagon < (1154022 / 1000000 : ℝ) := by
  have hs : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsmall : (1/100 : ℝ) ≤ 1 - 1 / Real.sqrt 5 := by
    have hhalf := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs.le
    linarith
  rw [show thetaCirc noisyPentagon = _ from pentagon_thetaCirc_linear (by norm_num) hsmall]
  exact pentagon_expression_lt

/-- The certified pentagon converse is more than 0.08 bits below the
blocked-rank comparison expression. -/
theorem noisyPentagon_rank_expression_gap :
    thetaCirc noisyPentagon + 8/100 <
      log2 (5/2) - binaryEntropy (1/100) - (1/100 : ℝ) * log2 (3/2) := by
  linarith [noisyPentagon_thetaCirc_lt, pentagon_rank_expression_gt]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
