import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDepth

/-! The combined law and density tests at one equal-width dyadic refinement. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

variable {X : Type*} [Fintype X]

/-- Weighted parent mass of a property among equal-width parent blocks. -/
noncomputable def regularityParentMass {P : ℕ} (bad : Fin P → Prop) : ℝ := by
  classical
  exact ∑ i, (if bad i then (1 : ℝ) else 0)/(P : ℝ)

/-- The actual fractional exceptional width is at most the sum of the two
separate budgets because every exceptional block passes one of the tests. -/
theorem regularityParentMass_or_le {P : ℕ} (A B : Fin P → Prop) :
    regularityParentMass (fun i => A i ∨ B i) ≤ regularityParentMass A+regularityParentMass B := by
  classical
  unfold regularityParentMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ha : A i <;> by_cases hb : B i <;> simp [ha,hb] <;> positivity

private theorem dyadic_entropy_drop_nonneg {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X) :
    0 ≤ shannonEntropy (dyadicLawMean hm p) - (∑ i, shannonEntropy (p i))/(m : ℝ) := by
  rw [dyadic_entropy_drop_eq hm p]
  exact div_nonneg (Finset.sum_nonneg fun i _ => klDivergence_nonneg _ _ (dyadicLawMean_absCont hm p i))
    (Nat.cast_nonneg m)

/-- The label-law exceptional blocks incur the stated entropy potential loss,
weighted by their exact fraction of the padded word width. -/
theorem regularity_law_mass_le_entropy_drop {P l : ℕ} (hP : 0 < P) (hl : 0 < l)
    (p : Fin P → Fin (2^l) → ProbDist X) :
    let m := 2^l
    let hm : 0 < (m : ℕ) := by dsimp [m]; positivity
    let bad (i : Fin P) := ∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))
    (2/((l : ℝ)^2*(m : ℝ)))*regularityParentMass bad ≤
      (∑ i, (shannonEntropy (dyadicLawMean hm (p i)) - (∑ j, shannonEntropy (p i j))/(m : ℝ)))/(P : ℝ) := by
  classical
  dsimp only
  unfold regularityParentMass
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : 0 < (2^l : ℕ) := by positivity
  let bad := ∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  by_cases hb : bad
  · simp only [show (∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))) from hb,ite_true]
    have hh := (dyadic_entropy_drop_ge_tv hm (p i) (1/(l : ℝ)) (by positivity) hb).le
    have he : 2/((l : ℝ)^2*((2^l : ℕ) : ℝ)) = 2*(1/(l : ℝ))^2/((2^l : ℕ) : ℝ) := by ring
    rw [he,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hh hP'.le
  · simp only [show (¬∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))) from hb,
      ite_false,zero_div,mul_zero]
    exact div_nonneg (dyadic_entropy_drop_nonneg hm (p i)) hP'.le

/-- The density exceptional blocks incur the stage density loss, weighted
by their exact fraction of the padded word width. -/
theorem regularity_density_mass_le_sqrt_drop {P l : ℕ} (hP : 0 < P) (hl : 0 < l)
    (x : Fin P → Fin (2^l) → ℝ) (hx : ∀ i j, 0 ≤ x i j) :
    let bad (i : Fin P) := meanDensity (x i) ≤ 2 ∧ ∃ j, 1/(l : ℝ) < |x i j-meanDensity (x i)|
    densityLossConstant l*regularityParentMass bad ≤ (∑ i, densityPotentialDrop (x i))/(P : ℝ) := by
  classical
  dsimp only
  unfold regularityParentMass
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : 0 < (2^l : ℕ) := by positivity
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  by_cases hb : meanDensity (x i) ≤ 2 ∧ ∃ j, 1/(l : ℝ) < |x i j-meanDensity (x i)|
  · obtain ⟨hpar,j,hj⟩ := hb
    rw [if_pos ⟨hpar,⟨j,hj⟩⟩,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (dyadic_densityPotentialDrop_ge hl (x i) (hx i) hpar ⟨j,hj.le⟩) hP'.le
  · simp only [hb,ite_false,zero_div,mul_zero]
    exact div_nonneg (densityPotentialDrop_nonneg hm (x i) (hx i)) hP'.le

/-- If both potential drops are within the stage budgets, the union of
exceptional parent blocks has at most the exact `1/l` width fraction. -/
theorem regularity_exception_fraction_le {P l : ℕ} (hP : 0 < P) (hl : 0 < l)
    (p : Fin P → Fin (2^l) → ProbDist X) (x : Fin P → Fin (2^l) → ℝ)
    (hx : ∀ i j, 0 ≤ x i j)
    (hE : let hm : 0 < (2^l : ℕ) := by positivity
      (∑ i, (shannonEntropy (dyadicLawMean hm (p i)) -
        (∑ j, shannonEntropy (p i j))/((2^l : ℕ) : ℝ)))/(P : ℝ) ≤ 1/((l : ℝ)^3*(2 : ℝ)^l))
    (hD : (∑ i, densityPotentialDrop (x i))/(P : ℝ) ≤ densityLossConstant l/(2*(l : ℝ))) :
    let hm : 0 < (2^l : ℕ) := by positivity
    regularityParentMass (fun i =>
      (∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))) ∨
      (meanDensity (x i) ≤ 2 ∧ ∃ j, 1/(l : ℝ) < |x i j-meanDensity (x i)|)) ≤ 1/(l : ℝ) := by
  let hm : 0 < (2^l : ℕ) := by positivity
  let A (i : Fin P) := ∃ j, 1/(l : ℝ) < tvDistance (p i j) (dyadicLawMean hm (p i))
  let B (i : Fin P) := meanDensity (x i) ≤ 2 ∧ ∃ j, 1/(l : ℝ) < |x i j-meanDensity (x i)|
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hχ := densityLossConstant_pos hl
  have hL := (regularity_law_mass_le_entropy_drop hP hl p).trans hE
  have hS := (regularity_density_mass_le_sqrt_drop hP hl x hx).trans hD
  have hA : regularityParentMass A ≤ 1/(2*(l : ℝ)) := by
    have ha : 0 < (2 : ℝ)/((l : ℝ)^2*(2 : ℝ)^l) := by positivity
    apply le_of_mul_le_mul_left _ ha
    rw [show (2/((l : ℝ)^2*(2 : ℝ)^l))*(1/(2*(l : ℝ))) =
      1/((l : ℝ)^3*(2 : ℝ)^l) by field_simp]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hL
  have hB : regularityParentMass B ≤ 1/(2*(l : ℝ)) := by
    apply le_of_mul_le_mul_left _ hχ
    simpa only [mul_one_div] using hS
  calc
    _ ≤ regularityParentMass A+regularityParentMass B := regularityParentMass_or_le A B
    _ ≤ 1/(2*(l : ℝ))+1/(2*(l : ℝ)) := add_le_add hA hB
    _ = _ := by ring

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
