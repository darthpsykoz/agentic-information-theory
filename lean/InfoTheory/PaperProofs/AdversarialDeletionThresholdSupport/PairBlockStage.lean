import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarking
import Mathlib.Algebra.Order.Floor.Ring

/-! Uniform block-lemma stage thresholds for the fixed accuracy parameter. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

set_option maxHeartbeats 1000000 in
/-- Choose the integer number of pieces and a single stage, uniformly over
all selected widths below the cutoff and all slopes in the fixed grid. -/
theorem pairBlock_stage_setup {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1/100)) :
    ∃ ν : ℕ, 0 < ν ∧ ∃ l₀ : ℕ, 110 ≤ l₀ ∧ ∀ l ≥ l₀, ∀ {B v : ℕ}, l ≤ B →
      (v : ℝ) ≤ 110*(B : ℝ)/l → ∀ k ∈ Set.Icc (0 : ℝ) 2,
      let β := θ/4
      let τ := θ/40
      let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
      let Λ := pairMarkError B l ν k β
      pairMarkPhaseError B l k β ≤ 4*τ*(B : ℝ) ∧ Λ ≤ 3*τ*(B : ℝ)/4 ∧ D ≤ 1 ∧
      (pairPhaseError B l v 0+pairPhaseError B l v k)/(B : ℝ) ≤ θ/4 ∧
      2*(Λ+4*(D-1/4)*(B : ℝ)+(4+β))+
        12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ θ/2*(B : ℝ) := by
  let β := θ/4
  let τ := θ/40
  have hθ₀ := hθ.1
  have hβ : 0 < β := div_pos hθ₀ (by norm_num)
  have hτ : 0 < τ := div_pos hθ₀ (by norm_num)
  let ν := ⌈(1536 : ℝ)/(θ*τ^2)⌉₊
  have hνR : 1536/(θ*τ^2) ≤ (ν : ℝ) := Nat.le_ceil _
  have hν₀ : 0 < (ν : ℝ) := (by positivity : 0 < 1536/(θ*τ^2)).trans_le hνR
  have hν : 0 < ν := Nat.cast_pos.mp hν₀
  let E := 34+5*(2+β)+110*(8+4*(2+β))
  let L := (ν : ℝ)*(1+2*(1+2)/β)*E
  let J := 2*L+8*1361/τ+2*(4+β)+31104*(ν : ℝ)/τ^2
  let M := max (110 : ℝ) (max (E/(4*τ)) (max (L/(3*τ/4)) (max (1361/(3*τ/4)) (max (8*E/θ) (4*J/θ)))))
  let l₀ := ⌈M⌉₊
  have hM₀ : M ≤ (l₀ : ℝ) := Nat.le_ceil M
  have hl₀ : 110 ≤ l₀ := by exact_mod_cast ((le_max_left _ _).trans hM₀ : (110 : ℝ) ≤ (l₀ : ℝ))
  refine ⟨ν,hν,l₀,hl₀,?_⟩
  intro l hl B v hBl hv k hk
  have hM : M ≤ (l : ℝ) := hM₀.trans (by exact_mod_cast hl)
  have hlR : (110 : ℝ) ≤ l := (le_max_left _ _).trans hM
  have hl₁ : 1 ≤ (l : ℝ) := by linarith only [hlR]
  have hlp : 0 < (l : ℝ) := by linarith only [hlR]
  have hBl' : (l : ℝ) ≤ B := by exact_mod_cast hBl
  have hBp : 0 < (B : ℝ) := hlp.trans_le hBl'
  let d := (B : ℝ)/l
  have hd : 0 ≤ d := div_nonneg hBp.le hlp.le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM₁ : E/(4*τ) ≤ (l : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM₂ : L/(3*τ/4) ≤ (l : ℝ) := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM₃ : 1361/(3*τ/4) ≤ (l : ℝ) := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  have hM₄ : 8*E/θ ≤ (l : ℝ) := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))))
  have hM₅ : 4*J/θ ≤ (l : ℝ) := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))))
  have hPhase : pairMarkPhaseError B l k β ≤ E*d := by
    have hh := mul_le_mul_of_nonneg_right (show 34+5*(k+β)+110*(8+4*(k+β)) ≤ E by
      dsimp only [E]; linarith only [hk.2]) hd
    dsimp only [d,pairMarkPhaseError] at hh ⊢
    ring_nf at hh ⊢
    linarith only [hh]
  have hFactor : (ν : ℝ)*(1+2*(1+k)/β) ≤ (ν : ℝ)*(1+2*(1+2)/β) := by
    have hh := div_le_div_of_nonneg_right (show 2*(1+k) ≤ 2*(1+2) by linarith only [hk.2]) hβ.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hν₀.le
  have hmark : pairMarkError B l ν k β ≤ L*d := by
    unfold pairMarkError
    have hF : 0 ≤ (ν : ℝ)*(1+2*(1+k)/β) := mul_nonneg hν₀.le
      (add_nonneg zero_le_one (div_nonneg (by linarith only [hk.1]) hβ.le))
    have hh := (mul_le_mul_of_nonneg_left hPhase hF).trans (mul_le_mul_of_nonneg_right hFactor (mul_nonneg hE hd))
    dsimp only [L]
    nlinarith only [hh]
  have hEp : E*d ≤ 4*τ*(B : ℝ) := by
    have hh := (div_le_iff₀ (by positivity : 0 < 4*τ)).mp hM₁
    have hp := mul_le_mul_of_nonneg_right hh hBp.le
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlp).mpr
    nlinarith only [hp]
  have hLp : L*d ≤ 3*τ*(B : ℝ)/4 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 3*τ/4)).mp hM₂
    have hp := mul_le_mul_of_nonneg_right hh hBp.le
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlp).mpr
    nlinarith only [hp]
  have hD : (1/4 : ℝ)+1361/(τ*(l : ℝ)) ≤ 1 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 3*τ/4)).mp hM₃
    have hh' : 1361 ≤ 3/4*(τ*(l : ℝ)) := by nlinarith only [hh]
    linarith only [(div_le_iff₀ (mul_pos hτ hlp)).mpr hh']
  have hph (k' : ℝ) (hk' : k' ∈ Set.Icc (0 : ℝ) 2) : pairPhaseError B l v k' ≤ E*d := by
    have hh := mul_le_mul_of_nonneg_left (show (v : ℝ) ≤ 110*d by dsimp [d]; ring_nf at hv ⊢; exact hv)
      (show 0 ≤ 8+4*k' by linarith only [hk'.1])
    have hs := mul_le_mul_of_nonneg_right (show 34+5*k'+110*(8+4*k') ≤ E from by
      dsimp only [E]; linarith only [hk'.2,hβ]) hd
    dsimp only [d,pairPhaseError] at hh hs ⊢
    ring_nf at hh hs ⊢
    linarith only [hh,hs]
  have hErr : (pairPhaseError B l v 0+pairPhaseError B l v k)/(B : ℝ) ≤ θ/4 := by
    have hh := (div_le_iff₀ hθ₀).mp hM₄
    have hq : 2*E/(l : ℝ) ≤ θ/4 := (div_le_iff₀ hlp).mpr (by nlinarith only [hh])
    have hp := mul_le_mul_of_nonneg_right hq hBp.le
    apply (div_le_iff₀ hBp).mpr
    have h₀ := hph 0 ⟨le_rfl,by norm_num⟩
    have h₁ := hph k hk
    dsimp only [d] at h₀ h₁
    ring_nf at hp h₀ h₁ ⊢
    linarith only [hp,h₀,h₁]
  have hTail : 384/((ν : ℝ)*τ^2) ≤ θ/4 := by
    have hh := (div_le_iff₀ (mul_pos hθ₀ (sq_pos_of_pos hτ))).mp hνR
    apply (div_le_iff₀ (mul_pos hν₀ (sq_pos_of_pos hτ))).mpr
    nlinarith only [hh]
  have hFloor : 2*(4+β) ≤ 2*(4+β)*d := by
    have hh := mul_le_mul_of_nonneg_left hBl' (show 0 ≤ 2*(4+β) by positivity)
    dsimp only [d]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hlp).mpr hh
  have hSq : 1/(l : ℝ)^2 ≤ 1/(l : ℝ) := by
    apply one_div_le_one_div_of_le hlp
    nlinarith only [mul_nonneg hlp.le (sub_nonneg.mpr hl₁)]
  have hFinal : 2*(pairMarkError B l ν k β+4*((1/4 : ℝ)+1361/(τ*(l : ℝ))-1/4)*(B : ℝ)+(4+β))+
      12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ θ/2*(B : ℝ) := by
    have hJ := (div_le_iff₀ hθ₀).mp hM₅
    have hJd : J*d ≤ θ/4*(B : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (show J ≤ θ/4*(l : ℝ) by nlinarith only [hJ]) hBp.le
      dsimp only [d]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hlp).mpr
      nlinarith only [hh]
    have hTail' := mul_le_mul_of_nonneg_right hTail hBp.le
    have hSq' := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 31104*(ν : ℝ)/τ^2*(B : ℝ) by positivity)
    dsimp only [J,d] at hJd hmark hFloor
    ring_nf at hJd hmark hFloor hTail' hSq' ⊢
    linarith only [hJd,hmark,hFloor,hTail',hSq']
  exact ⟨hPhase.trans hEp,hmark.trans hLp,hD,hErr,hFinal⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
