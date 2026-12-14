import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL
import InfoTheory.Known.MarkovSource

/-! The exact marginal-shifted KL identity for arbitrary finite output laws. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z]

/-- The law of a uniformly selected coordinate of a word drawn from `R`. -/
noncomputable def coordinateAverage {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z)) : ProbDist Z where
  pmf z := (∑ i, (R.map (fun x => x i)).pmf z) / n
  nonneg z := div_nonneg (Finset.sum_nonneg fun i _ => (R.map (fun x => x i)).nonneg z)
    (Nat.cast_nonneg n)
  sum_one := by
    change (∑ z, (∑ i : Fin n, (R.map (fun x => x i)).pmf z) / (n : ℝ)) = 1
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [ProbDist.sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self ((Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne')

/-- The integral of a sum of coordinate functions is `n` times its
integral under the coordinate-average marginal. -/
theorem coordinateAverage_expectation {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    (f : Z → ℝ) :
    (n : ℝ) * (∑ z, (coordinateAverage hn R).pmf z * f z) =
      ∑ x, R.pmf x * ∑ i : Fin n, f (x i) := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  rw [Finset.mul_sum]
  simp only [coordinateAverage]
  simp_rw [← mul_assoc, mul_div_cancel₀ _ hn', Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Known.MarkovSource.sum_map_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem coordinateAverage_pos {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    {x : Fin n → Z} (hx : 0 < R.pmf x) (i : Fin n) : 0 < (coordinateAverage hn R).pmf (x i) := by
  classical
  have hcoord : R.pmf x ≤ (R.map (fun x => x i)).pmf (x i) := by
    change R.pmf x ≤ ∑ y, if y i = x i then R.pmf y else 0
    simpa using
      (Finset.single_le_sum (f := fun y => if y i = x i then R.pmf y else 0)
        (fun y _ => by split_ifs <;> [exact R.nonneg y; exact le_rfl]) (Finset.mem_univ x))
  apply div_pos _ (Nat.cast_pos.mpr hn)
  exact hx.trans_le (hcoord.trans (Finset.single_le_sum
    (fun j _ => (R.map (fun x => x j)).nonneg (x i)) (Finset.mem_univ i)))

private theorem klNats_eq_unconditional_sum {A : Type*} [Fintype A] (P Q : ProbDist A) :
    klNats P Q = ∑ x, P.pmf x * Real.log (P.pmf x / Q.pmf x) := by
  rw [klNats_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [le_antisymm hx (P.nonneg x), zero_mul]
  · rfl

/-- Equation `kl-split` from the paper. Its correction is exact even when
`R` is not a product law or exchangeable and its marginal has zero atoms. -/
theorem marginalShiftKL {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) :
    let Qbar := coordinateAverage hn R
    klNats R (iidDist Q₀ n) = (n : ℝ) * klNats Qbar Q₀ + klNats R (iidDist Qbar n) := by
  intro Qbar
  simp_rw [klNats_eq_unconditional_sum]
  rw [coordinateAverage_expectation hn R (fun z => Real.log (Qbar.pmf z / Q₀.pmf z)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : R.pmf x = 0
  · simp [hx]
  have hR : 0 < R.pmf x := lt_of_le_of_ne (R.nonneg x) (Ne.symm hx)
  have hQbar (i) : 0 < Qbar.pmf (x i) := coordinateAverage_pos hn R hR i
  have hN : (iidDist Q₀ n).pmf x ≠ 0 := by
    change (∏ i : Fin n, Q₀.pmf (x i)) ≠ 0
    exact (Finset.prod_pos fun i _ => hQ₀ (x i)).ne'
  have hP : (iidDist Qbar n).pmf x ≠ 0 := by
    change (∏ i : Fin n, Qbar.pmf (x i)) ≠ 0
    exact (Finset.prod_pos fun i _ => hQbar i).ne'
  have he : Real.log ((iidDist Qbar n).pmf x / (iidDist Q₀ n).pmf x) =
      ∑ i, Real.log (Qbar.pmf (x i) / Q₀.pmf (x i)) := by
    change Real.log ((∏ i, Qbar.pmf (x i)) / ∏ i, Q₀.pmf (x i)) = _
    rw [← Finset.prod_div_distrib, Real.log_prod]
    exact fun i _ => div_ne_zero (hQbar i).ne' (hQ₀ (x i)).ne'
  rw [← he, Real.log_div hP hN, Real.log_div hx hP, Real.log_div hx hN]
  ring

/-- A KL budget on the warden's joint law bounds the contribution of
its average single-letter marginal. -/
theorem marginalShiftKL_lower_bound {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) :
    (n : ℝ) * klNats (coordinateAverage hn R) Q₀ ≤ klNats R (iidDist Q₀ n) := by
  rw [marginalShiftKL hn R Q₀ hQ₀]
  suffices h : 0 ≤ klNats R (iidDist (coordinateAverage hn R) n) by linarith
  apply mul_nonneg (Real.log_nonneg one_le_two) (Bridge.klDivergence_nonneg _ _ ?_)
  intro x hx
  by_contra h
  have hR : 0 < R.pmf x := lt_of_le_of_ne (R.nonneg x) (Ne.symm h)
  have hPos : 0 < (iidDist (coordinateAverage hn R) n).pmf x := by
    change 0 < ∏ i : Fin n, (coordinateAverage hn R).pmf (x i)
    exact Finset.prod_pos fun i _ => coordinateAverage_pos hn R hR i
  exact hPos.ne' hx

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
