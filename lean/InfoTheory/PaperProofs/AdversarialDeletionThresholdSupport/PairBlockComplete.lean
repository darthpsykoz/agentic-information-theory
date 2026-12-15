import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockMean
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockStage

/-! The uniform stage of Proposition 4. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

set_option maxHeartbeats 1700000 in
/-- Proposition 4. For every rational accuracy, uniformly over every large
stage and block width, the exact common signature fields of an actual finite
word class give the printed average LCS lower bound. The threshold families
must contain 1 and eventually contain each rational threshold at least 1. -/
theorem pairBlock_mean (θ : ℚ) (hθ : (θ : ℝ) ∈ Set.Ioo (0 : ℝ) (1/100))
    (Γ : ℕ → Set ℝ) (hΓ₀ : ∀ l, 1 ∈ Γ l)
    (hΓ : ∀ q : ℚ, 1 ≤ q → ∃ s : ℕ, ∀ l ≥ s, (q : ℝ) ∈ Γ l) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ C : Finset (List Bool), C.Nonempty → ∀ gaps : List Bool → List ℕ,
      ∀ {B v : ℕ} {ρ : ℝ}, l ≤ B → ρ ≤ 2 →
      (∀ w ∈ C, (gaps w).length = B) →
      (∀ w ∈ C, pairSelectedWidth (fun j => ((gaps w).getD j 0 : ℝ)) B = v ∧
        pairBlockDensity (fun j => ((gaps w).getD j 0 : ℝ)) B = ρ) →
      (∀ w ∈ C, PairBlockLocalEstimates (gaps w) l (Γ l)) →
      ∀ H : ℝ → ℝ, (∀ w ∈ C, ∀ t ≥ 0, 1+t ∈ Γ l →
        pairNormalizedExcess (fun j => ((gaps w).getD j 0 : ℝ)) B v t = H t) →
      (1+pairGain+pairAlpha*(ρ-1)-(θ : ℝ))*(B : ℝ) ≤ pairMean C (fun a b =>
        pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
  classical
  let β := (θ : ℝ)/4
  let N := ⌈(0.06 : ℝ)/β⌉₊
  let kR (i : ℕ) := 1+(i : ℝ)*β
  let kQ (i : ℕ) : ℚ := 1+(i : ℚ)*(θ/4)
  have hθ' := hθ.1
  have hθQ : 0 < θ := by exact_mod_cast hθ'
  have hβ : 0 < β := div_pos hθ' (by norm_num)
  have hK₁ (i : ℕ) : (1 : ℚ) ≤ 1+kQ i := by
    dsimp [kQ]
    have h := mul_nonneg (Nat.cast_nonneg i : (0 : ℚ) ≤ i) (div_nonneg hθQ.le (by norm_num : (0 : ℚ) ≤ 4))
    linarith only [h]
  have hK₂ (i : ℕ) : (1 : ℚ) ≤ 1+(kQ i+θ/4) := by
    linarith only [hK₁ i,div_nonneg hθQ.le (by norm_num : (0 : ℚ) ≤ 4)]
  have hmem (i : ℕ) : ∃ s : ℕ, ∀ l ≥ s, 1+kR i ∈ Γ l ∧ 1+(kR i+β) ∈ Γ l := by
    obtain ⟨s₁,hs₁⟩ := hΓ (1+kQ i) (hK₁ i)
    obtain ⟨s₂,hs₂⟩ := hΓ (1+(kQ i+θ/4)) (hK₂ i)
    refine ⟨max s₁ s₂,fun l hl => ⟨?_,?_⟩⟩
    · simpa [kQ,kR,β] using hs₁ l ((le_max_left _ _).trans hl)
    · simpa [kQ,kR,β] using hs₂ l ((le_max_right _ _).trans hl)
  choose s hs using hmem
  let M := (Finset.range (N+1)).sup s
  obtain ⟨ν,hν,L,hL,hstage⟩ := pairBlock_stage_setup hθ
  refine ⟨max M L,?_⟩
  intro l hl C hC gaps B v ρ hBl hρ hlen hcommon hreg H hH
  have hl' : L ≤ l := (le_max_right _ _).trans hl
  have hl₁ : 110 ≤ l := hL.trans hl'
  have hB : 0 < B := by omega
  have hBl' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  by_cases hx : -(181/1000 : ℝ) < ρ-1
  · have hv : (v : ℝ) ≤ 110*(B : ℝ)/l := by
      by_cases hv : v = 0
      · rw [hv,Nat.cast_zero]
        positivity
      · have hCn := hC
        obtain ⟨w,hw⟩ := hCn
        let g := fun j => ((gaps w).getD j 0 : ℝ)
        have hvw : pairSelectedWidth g B = v := (hcommon w hw).1
        have hρw : pairBlockDensity g B = ρ := (hcommon w hw).2
        have hp := pairPhaseAveragedExcess g (fun _ => Nat.cast_nonneg _) (l:=l) hB (by omega) (Γ l)
          (hvw.symm ▸ Nat.pos_of_ne_zero hv) (hρw.trans_le hρ)
          (by have hh := (hreg w hw).1; simpa only [hlen w hw] using hh)
          (by have hh := (hreg w hw).2; simpa only [hlen w hw] using hh)
        have h := hp.2.2.2.2.2 (by rwa [hρw]) hl₁
        rw [hvw] at h
        exact h.le
    apply pairBlock_mean_of_stage C hC gaps hθ hν hl₁ hBl hρ (Γ l) (hΓ₀ l) hlen hcommon hreg H hH
    intro i hi
    have hM : s i ≤ M := Finset.le_sup (f:=s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hΓ' := hs i l (hM.trans ((le_max_left _ _).trans hl))
    have hk : kR i ∈ Set.Icc (0 : ℝ) 2 := by
      refine ⟨by dsimp [kR]; positivity,?_⟩
      have hN : (N : ℝ) < 0.06/β+1 := Nat.ceil_lt_add_one (by positivity)
      have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr (show i ≤ N from hi)
      have hh := mul_lt_mul_of_pos_right (hi'.trans_lt hN) hβ
      have he : (0.06/β+1)*β = 0.06+β := by field_simp
      rw [he] at hh
      dsimp [kR]
      have hβ' : β < 1/400 := by dsimp [β]; linarith only [hθ.2]
      linarith only [hh,hβ']
    obtain ⟨he,hΛ,hD,hErr,hfinal⟩ := hstage l hl' hBl hv (kR i) hk
    exact ⟨hΓ'.1,hΓ'.2,he,hΛ,hD,hErr,hfinal⟩
  · have ha : 0 < pairAlpha := by linarith only [pairScalarBounds.1]
    have hg := (div_lt_iff₀ ha).mp pairScalarBounds.2.2.2.2.1
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hx) ha.le
    have hsmall : 1+pairGain+pairAlpha*(ρ-1)-(θ : ℝ) ≤ 1 := by nlinarith only [hg,hh,hθ']
    calc
      _ ≤ 1*(B : ℝ) := mul_le_mul_of_nonneg_right hsmall hBl'.le
      _ = (B : ℝ) := one_mul _
      _ ≤ _ := pairBlock_mean_one C hC gaps B hlen

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
