import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal

/-! Sharp mean-weight bound in the KL converse of Theorem 2. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z]

/-- Quadratic KL lower bound with a cubic error for a real active fraction.
Here `B` bounds the absolute centered likelihood ratio of the active row.
Outside the Taylor range the left side is nonpositive. -/
theorem binaryMarginal_kl_lower (Q₀ Q₁ P : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z)
    {q B : ℝ} (hq : 0 ≤ q) (hB : ∀ z, |Q₁.pmf z / Q₀.pmf z - 1| ≤ B)
    (hP : ∀ z, P.pmf z = Q₀.pmf z + q * (Q₁.pmf z - Q₀.pmf z)) :
    (1 - 8 * B * q) * q^2 * chiSqDivergence Q₁ Q₀ ≤ 2 * klNats P Q₀ := by
  let t (z : Z) := q * (Q₁.pmf z / Q₀.pmf z - 1)
  have he (z : Z) : P.pmf z = Q₀.pmf z * (1 + t z) := by
    rw [hP]
    dsimp [t]
    field_simp [(h₀ z).ne']
  have henergy : q^2 * chiSqDivergence Q₁ Q₀ = ∑ z, Q₀.pmf z * t z ^ 2 := by
    unfold chiSqDivergence
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ite_eq_right (h₀ z).not_ge]
    dsimp [t]
    field_simp [(h₀ z).ne']
  rw [mul_assoc, henergy]
  by_cases hs : B * q ≤ 1 / 2
  · have ht (z : Z) : |t z| ≤ B * q := by
      unfold t
      rw [abs_mul, abs_of_nonneg hq, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB z) hq
    have hc : (∑ z, Q₀.pmf z * t z) = 0 := by
      have hsum := P.sum_one
      simp_rw [he, mul_add, mul_one, Finset.sum_add_distrib, Q₀.sum_one] at hsum
      linarith only [hsum]
    rw [klNats_eq_sum]
    suffices h : (1 - 8 * B * q) * (∑ z, Q₀.pmf z * t z ^ 2) +
        2 * (∑ z, Q₀.pmf z * t z) ≤
        2 * ∑ z, if P.pmf z ≤ 0 then 0 else P.pmf z * Real.log (P.pmf z / Q₀.pmf z) by
      simpa only [hc, mul_zero, add_zero] using h
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have ht' := (ht z).trans hs
    have hp : 0 < P.pmf z := by
      rw [he]
      exact mul_pos (h₀ z) (by linarith [(abs_le.mp ht').1])
    rw [ite_eq_right hp.not_ge, he, mul_div_cancel_left₀ _ (h₀ z).ne']
    have hcubic : |t z|^3 ≤ B * q * t z^2 := by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht z) (sq_nonneg _)
    have hpoint : (1 - 8 * B * q) * t z^2 + 2 * t z ≤
        2 * ((1 + t z) * Real.log (1 + t z)) := by
      linarith only [hcubic, (abs_le.mp (tilted_log_quadratic ht')).1]
    linarith only [mul_le_mul_of_nonneg_left hpoint (Q₀.nonneg z)]
  · have hkl : 0 ≤ klNats P Q₀ := mul_nonneg (Real.log_nonneg one_le_two)
      (Bridge.klDivergence_nonneg P Q₀ (fun z h => ((h₀ z).ne' h).elim))
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs])
      (Finset.sum_nonneg fun z _ => mul_nonneg (Q₀.nonneg z) (sq_nonneg _))) (by positivity)

/-- Inverting the marginal KL bound. A coarse weight estimate `w² ≤ D n`
turns the cubic error into a linear term in `w`. -/
private theorem invert_cubic_weight {w n B D χ δ : ℝ}
    (hw : 0 ≤ w) (hn : 0 < n) (hB : 0 < B) (hD : 0 < D) (hχ : 0 < χ) (hδ : 0 < δ)
    (hcoarse : w^2 ≤ D * n)
    (hkl : n * ((1 - 8 * B * (w/n)) * (w/n)^2 * χ) ≤ 2 * δ) :
    w ≤ Real.sqrt (2*δ) / Real.sqrt χ * Real.sqrt n + 8 * B * D := by
  let C := 8 * B * D
  have hC : 0 < C := by unfold C; positivity
  by_cases hsmall : w ≤ C
  · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
  have hquad : χ * (w - C)^2 ≤ 2 * δ * n := by
    have he : χ * (w^2 - C*w) ≤
        n * ((1 - 8 * B * (w/n)) * (w/n)^2 * χ) * n := by
      unfold C
      field_simp [hn.ne']
      linarith only [mul_le_mul_of_nonneg_left hcoarse (show 0 ≤ 8*B*w by positivity)]
    have hsq : (w - C)^2 ≤ w^2 - C*w := by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hC.le]
    exact (mul_le_mul_of_nonneg_left hsq hχ.le).trans
      (he.trans (mul_le_mul_of_nonneg_right hkl hn.le))
  apply sub_le_iff_le_add.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hχ.le,
    Real.sq_sqrt hn.le, div_mul_eq_mul_div]
  exact (le_div_iff₀ hχ).mpr (by rw [mul_comm]; exact hquad)

/-- Theorem 2, KL converse, mean-weight step. The constants are uniform over
all finite distributions of messages and keys and all binary encoders. -/
theorem averageActiveWeight_le_kl_sharp (W : DMC Bool Z)
    (h₀ : ∀ z, 0 < W.trans false z)
    (htv : 0 < tvDistance (dmcRow W true) (dmcRow W false))
    {χ δ : ℝ} (hχdef : χ = chiSqDivergence (dmcRow W true) (dmcRow W false))
    (hχ : 0 < χ) (hδ : 0 < δ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ {A : Type*} [Fintype A] (π : ProbDist A)
      (enc : A → Fin n → Bool),
      klNats (codebookWardenLaw W π enc) (iidDist (dmcRow W false) n) ≤ δ →
        averageActiveWeight π enc ≤ Real.sqrt (2*δ) / Real.sqrt χ * Real.sqrt n + C := by
  let Q₀ := dmcRow W false
  let Q₁ := dmcRow W true
  let B := 1 + ∑ z, |Q₁.pmf z / Q₀.pmf z - 1|
  let D := δ / (2 * tvDistance Q₁ Q₀ ^ 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := div_pos hδ (mul_pos two_pos (pow_pos htv 2))
  refine ⟨8 * B * D, by positivity, 1, ?_⟩
  intro n hn A _ π enc hkl
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : 0 ≤ averageActiveWeight π enc :=
    Finset.sum_nonneg fun a _ => mul_nonneg (π.nonneg a)
      (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
  refine invert_cubic_weight hw hn' hB hD hχ hδ ?_ ?_
  · have h := (averageActiveWeight_sq_le_kl hn W π enc h₀).trans
      (mul_le_mul_of_nonneg_left hkl hn'.le)
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos (pow_pos htv 2))]
    change _ * (2 * tvDistance (dmcRow W true) (dmcRow W false) ^ 2) ≤ _
    linarith only [h]
  · have hb (z : Z) : |Q₁.pmf z / Q₀.pmf z - 1| ≤ B :=
      (Finset.single_le_sum (fun y (_ : y ∈ (Finset.univ : Finset Z)) =>
        abs_nonneg (Q₁.pmf y / Q₀.pmf y - 1)) (Finset.mem_univ z)).trans
        (le_add_of_nonneg_left zero_le_one)
    let R := codebookWardenLaw W π enc
    have hm := binaryMarginal_kl_lower Q₀ Q₁ (coordinateAverage hn R) h₀
      (div_nonneg hw hn'.le) hb (codebookWarden_marginal hn W π enc)
    rw [hχdef]
    refine (mul_le_mul_of_nonneg_left hm hn'.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((marginalShiftKL_lower_bound hn R Q₀ h₀).trans hkl)
      zero_le_two

run_cmd do
  for result in #[``binaryMarginal_kl_lower, ``averageActiveWeight_le_kl_sharp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
