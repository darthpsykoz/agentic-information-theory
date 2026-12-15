import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityEntropy

/-! Event control for the union of the complete children contained in an interval. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

variable {X : Type*} [Fintype X]

/-- Probability of an event in the finite output alphabet. -/
noncomputable def regularityEventMass (P : ProbDist X) (S : Finset X) : ℝ := ∑ x ∈ S, P.pmf x

theorem regularityEventMass_diff_le_tv (P Q : ProbDist X) (S : Finset X) :
    |regularityEventMass P S - regularityEventMass Q S| ≤ tvDistance P Q := by
  have h (A B : ProbDist X) : regularityEventMass A S - regularityEventMass B S ≤ tvDistance A B := by
    rw [tvDistance_eq_sum_pos]
    unfold regularityEventMass
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x ∈ S, max (A.pmf x-B.pmf x) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)
  have h₁ := h P Q
  have h₂ := h Q P
  rw [tvDistance_comm Q P] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

/-- Equal-weight mixing of any consecutive selection of complete children
preserves the uniform event-probability error. -/
theorem regularityEventMass_dyadicMean_diff_le {m : ℕ} (hm : 0 < m)
    (p : Fin m → ProbDist X) (q : ProbDist X) (S : Finset X) {η : ℝ}
    (h : ∀ i, tvDistance (p i) q ≤ η) :
    |regularityEventMass (dyadicLawMean hm p) S - regularityEventMass q S| ≤ η := by
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmean : regularityEventMass (dyadicLawMean hm p) S = (∑ i, regularityEventMass (p i) S)/(m : ℝ) := by
    unfold regularityEventMass dyadicLawMean
    simp only [← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hmean]
  have hh : (∑ i : Fin m, regularityEventMass (p i) S)/(m : ℝ)-regularityEventMass q S =
      (∑ i : Fin m, (regularityEventMass (p i) S-regularityEventMass q S))/(m : ℝ) := by
    rw [Finset.sum_sub_distrib,sub_div]
    simp [nsmul_eq_mul,mul_div_cancel_left₀,hmp.ne']
  rw [hh,abs_div,abs_of_pos hmp]
  apply (div_le_iff₀ hmp).mpr
  calc
    _ ≤ ∑ i : Fin m, |regularityEventMass (p i) S-regularityEventMass q S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, η := Finset.sum_le_sum fun i _ => (regularityEventMass_diff_le_tv _ _ S).trans (h i)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
