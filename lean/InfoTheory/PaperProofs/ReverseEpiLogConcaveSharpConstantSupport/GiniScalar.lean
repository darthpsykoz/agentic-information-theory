import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Polynomial

/-! The scalar gain-loss estimate for the normalized Gini bound. -/

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-- The closing argument of the Gini–entropy proof for a nonzero profile.
The inputs are the bookkeeping and gain-loss inequalities on that profile. -/
theorem gini_gap_of_gain_loss
    {q A J D x G gain loss : ℝ} (hA : 0 < A) (hAq : A ≤ q) (hAq' : A ≤ 1 - q)
    (hJ : 0 ≤ J) (hD0 : 0 ≤ D) (hDhalf : D ≤ 1 / 2)
    (hD : D ≤ (2 - q) * A + J) (hD' : D ≤ 2 * A)
    (hx0 : 0 ≤ x) (hxD : x ≤ D) (hx : x ≤ certificateCutoff)
    (hgain : gain ≤ q * A + A ^ 2 / 2 - J / 2) (hloss : A / 2 ≤ loss)
    (hloss' : 1 / 4 ≤ q → A - A ^ 2 / 3 ≤ loss)
    (hgap : 1 - G = loss - gain) :
    G ≤ collisionFactor x ∧ G < 1 := by
  have hs : x ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hx0 hxD 2
  by_cases hq : q < 1 / 4
  · have hprod := mul_pos hA (show 0 < 3 / 8 - q - A / 2 by linarith)
    have hgap' : A / 8 < 1 - G := by nlinarith only [hgain, hloss, hgap, hJ, hprod]
    have hprod' := mul_pos hA (show 0 < 1 / 8 - 4 * A / 9 by linarith)
    have hx' : x ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hx0 (hxD.trans hD') 2
    unfold collisionFactor
    constructor <;> nlinarith only [hprod', hx', hgap', hA]
  · let R := (1 - q - A) * A + J
    have hR : 0 ≤ R := add_nonneg (mul_nonneg (by linarith) hA.le) hJ
    have hgainLoss : A ^ 2 / 6 + R / 2 ≤ 1 - G := by
      have hR' := mul_nonneg (show 0 ≤ 1 - q - A by linarith) hA.le
      dsimp [R]
      nlinarith only [hgap, hgain, hloss' (le_of_not_gt hq), hR']
    have hstrict : G < 1 := by nlinarith [sq_pos_of_pos hA]
    refine ⟨?_, hstrict⟩
    unfold collisionFactor
    by_cases hlarge : 2 / 9 ≤ A
    · have hcut : x ≤ 27 / 100 := hx
      have hx' : x ^ 2 ≤ (27 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hcut 2
      have hA' : (2 / 9 : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by norm_num) hlarge 2
      nlinarith only [hx', hA', hgainLoss, hR]
    · let D₀ := (1 + A) * A
      have hD₀ : 0 ≤ D₀ := by positivity
      have hD₀' : D ≤ D₀ + R := by dsimp [D₀, R]; nlinarith only [hD]
      have h11 : (1 + A) ^ 2 ≤ 3 / 2 :=
        (pow_le_pow_left₀ (show 0 ≤ 1 + A by positivity)
          (show 1 + A ≤ 11 / 9 by linarith) 2).trans (by norm_num)
      have hsq₀ : D₀ ^ 2 ≤ (3 / 2) * A ^ 2 := by
        have h := mul_le_mul_of_nonneg_right h11 (sq_nonneg A)
        dsimp [D₀]
        nlinarith only [h]
      have hDsq : D ^ 2 ≤ D₀ ^ 2 + R := by
        rcases le_total D D₀ with h | h
        · exact (pow_le_pow_left₀ hD0 h 2).trans (by linarith)
        · have hprod : (D - D₀) * (D + D₀) ≤ R * 1 := by
            apply mul_le_mul <;> linarith
          nlinarith only [hprod]
      nlinarith only [hs, hDsq, hsq₀, hgainLoss, hR]

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
