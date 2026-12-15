import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarking

/-! Parameter bounds for the common two-ended leader prefix. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Uniform bounds on the slope, then on the piece size parameter, using
only the printed phase-excess estimate. -/
theorem pairTwoEnded_parameter_bounds (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {B l : ℕ} (hB : 0 < B) (hl : 110 ≤ l) (Γ : Set ℝ)
    (hv : 0 < pairSelectedWidth g B) (hρ : pairBlockDensity g B ≤ 2)
    (hx : pairBlockDensity g B-1 > -(181/1000 : ℝ))
    (hZ : ∀ a N, a+N≤B → |windowZeroCount g a N-pairBlockDensity g B*N| ≤ 7*(B : ℝ)/l)
    (hF : ∀ a N, a+N≤B → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ B →
      |slidingDeficit (fun i => g (a+i)) N c h - (N : ℝ)/B*slidingDeficit g B c h|
        ≤ (5*c+8)*(B : ℝ)/l + 3*c*h)
    {k β τ : ℝ} (hk : k ∈ Set.Ioc (0 : ℝ) 2) (hβ : 0 < β) (hτ : τ ∈ Set.Ioo (0 : ℝ) (1/8))
    (hΓk : 1+k ∈ Γ) (_hΓkβ : 1+(k+β) ∈ Γ)
    (hE : pairMarkPhaseError B l k β ≤ 4*τ*(B : ℝ)) :
    let H := pairNormalizedExcess g B (pairSelectedWidth g B)
    let V := (H k-H (k+β))/β
    let S := H k+k*V
    let u := (1-2*τ)/(2+S)
    V ∈ Set.Icc (0 : ℝ) 1 ∧ -4*τ ≤ S ∧ S ≤ 4 ∧ 0 < u ∧ u ≤ 1/2 ∧ (2+S)*u=1-2*τ := by
  let v := pairSelectedWidth g B
  let H := pairNormalizedExcess g B v
  let V := (H k-H (k+β))/β
  let S := H k+k*V
  let u := (1-2*τ)/(2+S)
  have hk' : 0 ≤ k := hk.1.le
  have hkβ : k ≤ k+β := by linarith only [hβ]
  obtain ⟨ha,hm,hL,_,hH,hscale⟩ := pairPhaseAveragedExcess g hg hB (by omega) Γ hv hρ hZ hF
  have hV₀ : 0 ≤ V := by
    exact div_nonneg (sub_nonneg.mpr (hm hk' (hk'.trans hkβ) hkβ)) hβ.le
  have hV₁ : V ≤ 1 := by
    have hLip := (hL.dist_le_mul k hk' (k+β) (hk'.trans hkβ))
    rw [Real.dist_eq,Real.dist_eq] at hLip
    have hh : |k-(k+β)| = β := by rw [show k-(k+β) = -β by ring,abs_neg,abs_of_pos hβ]
    rw [hh] at hLip
    apply (div_le_one hβ).mpr
    have hbound := le_abs_self (H k-H (k+β))
    simpa only [NNReal.coe_one,one_mul] using hbound.trans hLip
  have hSp : S ≤ 4 := by
    have hmono := hm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hk' hk'
    dsimp only [S]
    linarith only [hmono,hH,hρ,(mul_le_mul_of_nonneg_left hV₁ hk').trans (by simpa using hk.2)]
  have hSm : -4*τ ≤ S := by
    have hmain := (abs_le.mp (ha k hk' hΓk 0 B (by simp))).2
    have hx₀ : 0 ≤ pairPhaseExcess g 0 B v k := by
      unfold pairPhaseExcess
      positivity
    have hsmall : (v : ℝ) < 110*(B : ℝ)/l := hscale hx hl
    have hErr := phaseError_le_markPhaseError hk' hkβ hsmall
    have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
    have hHk : -4*τ ≤ H k := by
      apply (le_of_mul_le_mul_left _ hb)
      dsimp only [H,v] at *
      nlinarith only [hmain,hx₀,hErr,hE]
    dsimp only [S]
    exact hHk.trans (le_add_of_nonneg_right (mul_nonneg hk' hV₀))
  have hden : 0 < 2+S := by linarith only [hSm,hτ.2]
  refine ⟨⟨hV₀,hV₁⟩,hSm,hSp,div_pos (by linarith only [hτ.2]) hden,?_,?_⟩
  · apply (div_le_iff₀ hden).mpr
    linarith only [hSm]
  · change (2+S)*((1-2*τ)/(2+S)) = 1-2*τ
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hden.ne']

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
