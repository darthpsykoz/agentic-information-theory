import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDepth

/-! Enough dyadic levels for the two-potential depth argument. -/

open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The dyadic padded lengths eventually admit all the rounds counted in the
printed depth budget. The stage is held fixed. -/
theorem regularityDepthBudget_fits {l : ℕ} (hl : 0 < l) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, (regularityDepthBudget l (2^T)+2)*l ≤ T := by
  let A := 2*(l : ℝ)^5*(2 : ℝ)^l
  let χ := densityLossConstant l
  let K := 2*A*(l : ℝ)/Real.log 2
  let D := (2*(l : ℝ)/χ+2)*(l : ℝ)
  let T₀ := ⌈max (2 : ℝ) (max ((4*K)^2) (2*D))⌉₊
  have hχ : 0 < χ := densityLossConstant_pos hl
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K,A]; positivity
  refine ⟨T₀,?_⟩
  intro T hT
  have hb : max (2 : ℝ) (max ((4*K)^2) (2*D)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hT)
  have hT₂ := (le_max_left _ _).trans hb
  have hTK : (4*K)^2 ≤ (T : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hTD : 2*D ≤ (T : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hpowlog : log2 (((2 : ℕ)^T : ℕ) : ℝ) = (T : ℝ) := by
    unfold log2
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ hlog₂.ne']
  have hlog : Real.log (2+(T : ℝ)) ≤ 2*Real.sqrt (2+(T : ℝ)) := by
    have hp : 0 < 2+(T : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at h
    linarith only [h]
  have hsqrt : Real.sqrt (2+(T : ℝ)) ≤ 2*Real.sqrt (T : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg T : 0 ≤ (T : ℝ)),hT₂]
  have hsqrtK : 4*K ≤ Real.sqrt (T : ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg T)).mpr hTK
  have hmain : A*log2 (2+(T : ℝ))*(l : ℝ) ≤ (T : ℝ)/2 := by
    unfold log2
    have h₁ := mul_le_mul_of_nonneg_right hlog (show 0 ≤ A*(l : ℝ)/Real.log 2 by dsimp [A]; positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsqrt hK
    have h₃ := mul_le_mul_of_nonneg_right hsqrtK (Real.sqrt_nonneg (T : ℝ))
    dsimp only [K] at h₂ h₃
    rw [← pow_two,Real.sq_sqrt (Nat.cast_nonneg T)] at h₃
    ring_nf at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  have hB : (regularityDepthBudget l (2^T) : ℝ) ≤ A*log2 (2+(T : ℝ))+2*(l : ℝ)/χ := by
    unfold regularityDepthBudget
    rw [hpowlog,Nat.cast_add]
    have hpos : 0 ≤ log2 (2+(T : ℝ)) := div_nonneg
      (Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ T from Nat.cast_nonneg T])) hlog₂.le
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hχ' : 0 ≤ 2*(l : ℝ)/χ := by positivity
    exact add_le_add (Nat.floor_le (mul_nonneg hA hpos)) (Nat.floor_le hχ')
  have hBig := mul_le_mul_of_nonneg_right (add_le_add_right hB 2) (Nat.cast_nonneg l)
  have hfinal : ((regularityDepthBudget l (2^T) : ℝ)+2)*(l : ℝ) ≤ T := by
    dsimp only [D] at hTD
    nlinarith only [hBig,hTD,hmain]
  exact_mod_cast hfinal

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
