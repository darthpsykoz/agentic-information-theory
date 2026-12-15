import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLabelEvent
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SubintervalDeficit

/-! Actual regularity for progression widths on runs of complete children. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem regularity_interval_deficit_from_probability {B U : ℕ} (hB : 0 < B) (hU : U≤B)
    {c η w fB fU pB pU : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hw : 0 ≤ w)
    (h₁ : fB ≤ c*(B : ℝ)*pB ∧ c*(B : ℝ)*pB ≤ fB+2*c*w)
    (h₂ : fU ≤ c*(U : ℝ)*pU ∧ c*(U : ℝ)*pU ≤ fU+2*c*w)
    (hp : |pU-pB| ≤ η) :
    |fU-(U : ℝ)/(B : ℝ)*fB| ≤ c*(η*(B : ℝ)+2*w) := by
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hUB : (U : ℝ) ≤ B := Nat.cast_le.mpr hU
  let t := (U : ℝ)/(B : ℝ)
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one hB').mpr hUB
  have hmul (z : ℝ) : t*(c*(B : ℝ)*z) = c*(U : ℝ)*z := by dsimp only [t]; field_simp
  have hscaled₀ := mul_le_mul_of_nonneg_left h₁.1 ht₀
  have hscaled₁ := mul_le_mul_of_nonneg_left h₁.2 ht₀
  rw [hmul] at hscaled₀ hscaled₁
  have hscaled₂ := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ 2*c*w by positivity)
  have hprobA := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (show 0 ≤ c*(U : ℝ) by positivity)
  have hprobB := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 (show 0 ≤ c*(U : ℝ) by positivity)
  have hscale := mul_le_mul_of_nonneg_right hUB (show 0 ≤ c*η from mul_nonneg hc hη)
  change |fU-t*fB| ≤ _
  exact abs_le.mpr ⟨by nlinarith only [hscaled₀,hscaled₁,hscaled₂,hprobA,hscale,h₂.2],
    by nlinarith only [hscaled₀,hscaled₁,hscaled₂,hprobB,hscale,h₂.1]⟩

set_option maxHeartbeats 900000 in
/-- The displayed $c(\eta B+2w)$ bound on the union of complete children,
using Lemma 7 on the actual translated label-tail event. -/
theorem regularity_inner_progression_width {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L m n first count k : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hm : 0 < m) (hn : 0 < n) (hfit : first+count≤m)
    (left : ℤ) (j : J) (hk : k≤(cfg j).last) {η : ℝ} (hη : 0 ≤ η)
    (hTV : ∀ i : Fin m,
      tvDistance (regularityIntervalLabelLaw g cfg hL hn (left+((i.val*n : ℕ) : ℤ)))
        (regularityIntervalLabelLaw g cfg hL (Nat.mul_pos hm hn) left) ≤ η) :
    let c := ((cfg j).numerator : ℝ)/(cfg j).denominator
    let w := pairingWidth (cfg j).base k
    let B := m*n
    let U := count*n
    let leftU := left+((first*n : ℕ) : ℤ)
    |slidingDeficit (fun i => (g (leftU+(i : ℤ)) : ℝ)) U c w -
      (U : ℝ)/(B : ℝ)*slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) B c w| ≤ c*(η*(B : ℝ)+2*w) := by
  classical
  let c := ((cfg j).numerator : ℝ)/(cfg j).denominator
  let w := pairingWidth (cfg j).base k
  let B := m*n
  let U := count*n
  let leftU := left+((first*n : ℕ) : ℤ)
  have hB : 0 < B := Nat.mul_pos hm hn
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw : 0 < w := Nat.mul_pos (cfg j).base_pos (by positivity)
  by_cases hcount : 0 < count
  · let S : Finset (J → Fin (L+2)) := Finset.univ.filter fun y => k < (y j).val
    let pB := regularityIntervalLabelLaw g cfg hL hB left
    let p (i : Fin count) := regularityIntervalLabelLaw g cfg hL hn (leftU+((i.val*n : ℕ) : ℤ))
    have hTV' (i : Fin count) : tvDistance (p i) pB ≤ η := by
      let t : Fin m := ⟨first+i.val,by have := i.isLt; omega⟩
      have hpos : leftU+((i.val*n : ℕ) : ℤ) = left+((t.val*n : ℕ) : ℤ) := by
        dsimp only [leftU,t]
        push_cast
        ring
      unfold p pB
      simpa only [hpos] using hTV t
    have hP := regularityEventMass_dyadicMean_diff_le hcount p pB S hTV'
    have href : regularityIntervalLabelLaw g cfg hL (Nat.mul_pos hcount hn) leftU = dyadicLawMean hcount p :=
      regularityIntervalLabelLaw_refine g cfg hL hcount hn leftU
    rw [← href] at hP
    dsimp only [pB,S] at hP
    rw [regularityIntervalLabelLaw_tail_eq g cfg hL _ _ j hk,
      regularityIntervalLabelLaw_tail_eq g cfg hL _ _ j hk] at hP
    have h₁ := thresholdTokenDemandSandwich g (cfg j).numerator (cfg j).denominator (cfg j).base k (cfg j).last
      (cfg j).numerator_pos (cfg j).denominator_pos (cfg j).base_pos hk left B hB
    have h₂ := thresholdTokenDemandSandwich g (cfg j).numerator (cfg j).denominator (cfg j).base k (cfg j).last
      (cfg j).numerator_pos (cfg j).denominator_pos (cfg j).base_pos hk leftU U (Nat.mul_pos hcount hn)
    exact regularity_interval_deficit_from_probability hB (Nat.mul_le_mul_right n (by omega))
      hc hη (Nat.cast_nonneg w) h₁ h₂ hP
  · have hzero : count = 0 := by omega
    have hU : U=0 := by simp [U,hzero]
    dsimp only
    change |slidingDeficit (fun i => (g (leftU+(i : ℤ)) : ℝ)) U c w -
      (U : ℝ)/(B : ℝ)*slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) B c w| ≤ c*(η*(B : ℝ)+2*w)
    rw [hU]
    have hF : slidingDeficit (fun i => (g (leftU+(i : ℤ)) : ℝ)) 0 c w = 0 := by
      unfold slidingDeficit
      rw [show 0+1-w = 0 by omega]
      simp
    rw [hF]
    simp only [Nat.cast_zero,zero_div,zero_mul,sub_zero,abs_zero]
    positivity

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
