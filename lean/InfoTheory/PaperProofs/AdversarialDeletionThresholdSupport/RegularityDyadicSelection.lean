import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDyadicLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityException

/-! Selecting the actual dyadic partition of a padded gap word. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Fraction of exceptional depth blocks in the padded gap word. -/
noncomputable def regularityDyadicExceptionalMass (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L) (T d l : ℕ) : ℝ :=
  regularityParentMass fun i : Fin (2^d) =>
    (∃ j : Fin (2^l), 1/(l : ℝ) < tvDistance
      (regularityDyadicLabelLaw g cfg hL T (d+l) (regularityChildIndex i j))
      (regularityDyadicLabelLaw g cfg hL T d i)) ∨
    (regularityDyadicDensity g T d i ≤ 2 ∧ ∃ j : Fin (2^l),
      1/(l : ℝ) < |regularityDyadicDensity g T (d+l) (regularityChildIndex i j)-
        regularityDyadicDensity g T d i|)

theorem regularityDyadicExceptionalMass_le (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L T d l : ℕ} (hL : ∀ j, (cfg j).last ≤ L) (hl : 0 < l) (h : d+l≤T)
    (hE : regularityConditionalLabelEntropy g cfg hL T d -
        regularityConditionalLabelEntropy g cfg hL T (d+l) ≤ 1/((l : ℝ)^3*(2 : ℝ)^l))
    (hD : regularityDyadicDensityPotential g T d - regularityDyadicDensityPotential g T (d+l) ≤
        densityLossConstant l/(2*(l : ℝ))) :
    regularityDyadicExceptionalMass g cfg hL T d l ≤ 1/(l : ℝ) := by
  let p (i : Fin (2^d)) (j : Fin (2^l)) := regularityDyadicLabelLaw g cfg hL T (d+l) (regularityChildIndex i j)
  let x (i : Fin (2^d)) (j : Fin (2^l)) := regularityDyadicDensity g T (d+l) (regularityChildIndex i j)
  have hm : 0 < (2^l : ℕ) := by positivity
  have hp (i : Fin (2^d)) : regularityDyadicLabelLaw g cfg hL T d i = dyadicLawMean hm (p i) :=
    regularityDyadicLabelLaw_refine g cfg hL h i
  have hx (i : Fin (2^d)) : regularityDyadicDensity g T d i = meanDensity (x i) :=
    regularityDyadicDensity_refine g h i
  have hE' := regularityConditionalLabelEntropy_drop g cfg hL h
  have hD' := regularityDyadicDensityPotential_drop g h
  have HH : (∑ i, (shannonEntropy (dyadicLawMean hm (p i))-(∑ j, shannonEntropy (p i j))/((2^l : ℕ) : ℝ)))/
       ((2^d : ℕ) : ℝ) ≤ 1/((l : ℝ)^3*(2 : ℝ)^l) := by
    simp_rw [dyadic_entropy_drop_eq hm]
    rw [hE'] at hE
    simp_rw [hp] at hE
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hE
  have hres := regularity_exception_fraction_le (P:=2^d) (by positivity) hl p x
    (fun _ _ => regularityDyadicDensity_nonneg g T (d+l) _) HH (hD' ▸ hD)
  unfold regularityDyadicExceptionalMass
  simp_rw [hp,hx]
  exact hres

private theorem regularityConditionalLabelEntropy_upper (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L T d : ℕ} (hL : ∀ j, (cfg j).last ≤ L) :
    regularityConditionalLabelEntropy g cfg hL T d ≤ (Fintype.card J : ℝ)*log2 (L+2) := by
  let C := (Fintype.card J : ℝ)*log2 (L+2)
  have hH (i : Fin (2^d)) : shannonEntropy (regularityDyadicLabelLaw g cfg hL T d i) ≤ C := by
    have h := shannonEntropy_le_log2_card (regularityDyadicLabelLaw g cfg hL T d i)
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
    unfold C log2 at *
    push_cast at h
    rwa [Real.log_pow,mul_div_assoc] at h
  unfold regularityConditionalLabelEntropy
  apply (div_le_iff₀ (show 0 < (2 : ℝ)^d by positivity)).mpr
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hH i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using h

set_option maxHeartbeats 1200000 in
/-- With enough room for the manuscript's budgeted rounds, the actual padded
gap law has a depth in that range with exceptional width at most `P/l`. -/
theorem exists_actual_regularity_depth (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L T l : ℕ} (hL : ∀ j, (cfg j).last ≤ L) (hl : 0 < l) (hLT : L ≤ T)
    (hJ : Fintype.card J ≤ 2*l^2) (hz : gapCount g 0 (2^T) ≤ 2^T)
    (hfit : (regularityDepthBudget l (2^T)+2)*l ≤ T) :
    ∃ s ∈ Finset.Icc 1 (regularityDepthBudget l (2^T)+1),
      regularityDyadicExceptionalMass g cfg hL T (s*l) l ≤ 1/(l : ℝ) := by
  let n := regularityDepthBudget l (2^T)+1
  let d (s : ℕ) := (min s n+1)*l
  let E (s : ℕ) := regularityConditionalLabelEntropy g cfg hL T (d s)
  let D (s : ℕ) := regularityDyadicDensityPotential g T (d s)
  have hd (s : ℕ) : d s ≤ T := by
    apply le_trans _ hfit
    exact Nat.mul_le_mul_right l (by dsimp [n]; omega)
  have hdm : Monotone d := fun i j hij => Nat.mul_le_mul_right l (Nat.add_le_add_right (min_le_min_right n hij) 1)
  have hE : Antitone E := fun i j hij => regularityConditionalLabelEntropy_antitone g cfg hL (hdm hij) (hd j)
  have hD : Antitone D := fun i j hij => regularityDyadicDensityPotential_antitone g (hdm hij) (hd j)
  have hE_nonneg (s : ℕ) : 0 ≤ E s := by
    unfold E regularityConditionalLabelEntropy
    exact div_nonneg (Finset.sum_nonneg fun _ _ => shannonEntropy_nonneg _) (by positivity)
  have hD_nonneg (s : ℕ) : 0 ≤ D s := by unfold D regularityDyadicDensityPotential meanDensity; positivity
  have hLog : log2 (((2 : ℕ)^T : ℕ) : ℝ) = (T : ℝ) := by
    unfold log2
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne'
  have hLogL : log2 ((L : ℝ)+2) ≤ log2 (2+log2 (((2 : ℕ)^T : ℕ) : ℝ)) := by
    rw [hLog]
    unfold log2
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    have hh : (L : ℝ) ≤ T := Nat.cast_le.mpr hLT
    exact Real.log_le_log (by positivity) (by linarith only [hh])
  have hE₀ : E 0 ≤ 2*(l : ℝ)^2*log2 (2+log2 (((2 : ℕ)^T : ℕ) : ℝ)) := by
    apply (regularityConditionalLabelEntropy_upper g cfg hL).trans
    have hJ' : (Fintype.card J : ℝ) ≤ 2*(l : ℝ)^2 := by exact_mod_cast hJ
    have hlog : 0 ≤ log2 ((L : ℝ)+2) :=
      div_nonneg (Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]))
        (Real.log_nonneg (by norm_num))
    exact mul_le_mul hJ' hLogL hlog (by positivity)
  obtain ⟨s,hs,hEs,hDs⟩ := exists_pair_regularity_depth hl E D hE₀
    (regularityDyadicDensityPotential_le_one g hz (hd 0)) hE_nonneg hD_nonneg hE hD
  have hs' := Finset.mem_Icc.mp hs
  have hs₀ : s-1 ≤ n := (Nat.sub_le _ _).trans hs'.2
  have hd₁ : d (s-1)=s*l := by dsimp only [d]; rw [min_eq_left hs₀]; congr 1; omega
  have hd₂ : d s=s*l+l := by dsimp only [d]; rw [min_eq_left hs'.2]; ring
  refine ⟨s,hs,regularityDyadicExceptionalMass_le g cfg hL hl (hd₂ ▸ hd s) ?_ ?_⟩
  · simpa only [E,hd₁,hd₂] using hEs
  · simpa only [D,hd₁,hd₂] using hDs

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
