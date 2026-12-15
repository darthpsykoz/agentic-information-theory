import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreIntervals

/-! Unit-interval summation for a pair of independent active blocks. -/

open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Y : Type*} [Fintype Y]

/-- The tilted active tail in (unit-com). -/
def activeTiltTail (B : DMC Bool Y) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ z : Fin m → Y, if u ≤ activeScoreSum B z then
    (iidDist (dmcRow B true) m).pmf z * Real.exp (-activeScoreSum B z) else 0

/-- The rival event after the change of measure on the second private block. -/
def activeRivalTail (B : DMC Bool Y) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ x : Fin m → Y, ∑ y : Fin m → Y,
    if u ≤ activeScoreSum B x ∧ activeScoreSum B x ≤ activeScoreSum B y then
      (iidDist (dmcRow B true) m).pmf x * (iidDist (dmcRow B true) m).pmf y *
        Real.exp (-activeScoreSum B y) else 0

private theorem tilt_step (B : DMC Bool Y) (m : ℕ) (t : ℝ) :
    activeTiltTail B m t ≤
      activeUnitMass B m t * Real.exp (-t) + activeTiltTail B m (t + 1) := by
  let P := iidDist (dmcRow B true) m
  rw [activeUnitMass, Finset.sum_mul, activeTiltTail, activeTiltTail, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : t ≤ activeScoreSum B z
  · rcases lt_or_ge (activeScoreSum B z) (t + 1) with hz | hz
    · simp only [h, hz, hz.not_ge, and_self, ite_true, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) (P.nonneg z)
    · simp [h, hz, hz.not_gt]
  · have hz : ¬t + 1 ≤ activeScoreSum B z := by linarith
    simp [h, hz]

/-- The geometric sum is finite because the score has finite range.
An atom at t + 1 passes to the next interval. -/
theorem activeTiltTail_le (B : DMC Bool Y) (m : ℕ) (u : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, activeUnitMass B m t ≤ c) :
    activeTiltTail B m u ≤ c / (1 - Real.exp (-1)) * Real.exp (-u) := by
  have hd : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hstep : ∀ (k : ℕ) (t : ℝ), (∀ z : Fin m → Y, activeScoreSum B z < t + k) →
      activeTiltTail B m t ≤ c / (1 - Real.exp (-1)) * Real.exp (-t) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have he : activeTiltTail B m t = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        exact ite_eq_right (not_le.mpr (by simpa using ht z))
      rw [he]
      exact mul_nonneg (div_nonneg hc hd.le) (Real.exp_nonneg _)
    | succ k ih =>
      intro t ht
      have ht' (z : Fin m → Y) : activeScoreSum B z < t + 1 + k := by
        have hz := ht z
        rw [Nat.cast_succ] at hz
        linarith only [hz]
      refine (tilt_step B m t).trans ((add_le_add
        (mul_le_mul_of_nonneg_right (h t) (Real.exp_nonneg _)) (ih (t + 1) ht')).trans_eq ?_)
      rw [neg_add, Real.exp_add]
      field_simp
      ring
  obtain ⟨L, hL⟩ := (Set.finite_range (activeScoreSum B (m := m))).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (L - u)
  exact hstep N u fun z => (hL (Set.mem_range_self z)).trans_lt (by linarith only [hN])

private theorem rival_of_tilt (B : DMC Bool Y) (m : ℕ) (u : ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ht : ∀ t, activeTiltTail B m t ≤ C * Real.exp (-t)) :
    activeRivalTail B m u ≤ C^2 * Real.exp (-u) := by
  let P := iidDist (dmcRow B true) m
  calc
    _ ≤ C * activeTiltTail B m u := by
      rw [activeRivalTail, activeTiltTail, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : u ≤ activeScoreSum B x
      · simp only [hx, true_and, ite_true]
        have hh := mul_le_mul_of_nonneg_left (ht (activeScoreSum B x)) (P.nonneg x)
        rw [activeTiltTail, Finset.mul_sum, mul_left_comm (P.pmf x) C] at hh
        simpa only [P, mul_ite, mul_zero, mul_assoc] using hh
      · simp [hx]
    _ ≤ C * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (ht u) hC
    _ = _ := by ring

/-- Two applications of the same unit-interval bound, first conditional
on the true score and then averaged over that score. -/
theorem activeRivalTail_le (B : DMC Bool Y) (m : ℕ) (u : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, activeUnitMass B m t ≤ c) :
    activeRivalTail B m u ≤ (c / (1 - Real.exp (-1)))^2 * Real.exp (-u) := by
  have hd := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  exact rival_of_tilt B m u (div_nonneg hc hd) (fun t => activeTiltTail_le B m t hc h)

/-- A bound that does not require anti-concentration or positive variance. -/
theorem activeRivalTail_crude (B : DMC Bool Y) (m : ℕ) (u : ℝ) :
    activeRivalTail B m u ≤ Real.exp (-u) := by
  let P := iidDist (dmcRow B true) m
  have ht (t : ℝ) : activeTiltTail B m t ≤ 1 * Real.exp (-t) := by
    rw [← P.sum_one, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) (P.nonneg z)
    · exact mul_nonneg (P.nonneg z) (Real.exp_nonneg _)
  simpa using rival_of_tilt B m u zero_le_one ht

end

run_cmd do
  for result in #[``activeTiltTail_le, ``activeRivalTail_le, ``activeRivalTail_crude] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
