import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite Bernoulli identities for the survivor estimate in a binary local view. -/

open scoped BigOperators

namespace InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The expectation of a statistic of the subset retained independently at rate `p`. -/
def retainExpectation (T : Finset ι) (p : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ T.powerset, (∏ i ∈ T, if i ∈ S then p else 1 - p) * f S

private theorem retainExpectation_insert {T : Finset ι} {i : ι} (hi : i ∉ T)
    (p : ℝ) (f : Finset ι → ℝ) :
    retainExpectation (insert i T) p f =
      retainExpectation T p (fun S => (1 - p) * f S + p * f (insert i S)) := by
  unfold retainExpectation
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
  have hprod : (∏ j ∈ T, if j ∈ insert i S then p else 1 - p) =
      ∏ j ∈ T, if j ∈ S then p else 1 - p := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [Finset.mem_insert, hne]
  rw [Finset.prod_insert hi, Finset.prod_insert hi, hprod]
  simp only [hiS, ite_false, Finset.mem_insert_self, ite_true]
  ring

/-- Pairing a statistic with the centered survivor count splits into coordinate terms. -/
theorem retainExpectation_centered_card (T : Finset ι) (p : ℝ) (f : Finset ι → ℝ) :
    retainExpectation T p (fun S => ((S.card : ℝ) - p * T.card) * f S) =
      ∑ i ∈ T, retainExpectation T p
        (fun S => (if i ∈ S then 1 - p else -p) * f S) := by
  unfold retainExpectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← Finset.mul_sum]
  congr 1
  have hc : (∑ i ∈ T, if i ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    have hfilter : T.filter (fun i => i ∈ S) = S := by
      ext i
      exact ⟨fun hi => (Finset.mem_filter.mp hi).2,
        fun hi => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS hi, hi⟩⟩
    simp [hfilter]
  calc
    ((S.card : ℝ) - p * T.card) * f S =
        (∑ i ∈ T, ((if i ∈ S then (1 : ℝ) else 0) - p)) * f S := by
      rw [Finset.sum_sub_distrib, hc, Finset.sum_const, nsmul_eq_mul, mul_comm p]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]

/-- Count the retained coordinates whose removal changes a successful set into a failure. -/
def pivotalSurvivorCount (A : Finset ι → Prop) [DecidablePred A] (S : Finset ι) : ℕ :=
  (S.filter (fun i => A S ∧ ¬ A (S.erase i))).card

private theorem retainExpectation_pivotal_coord (T : Finset ι) (p : ℝ)
    (A : Finset ι → Prop) [DecidablePred A] (hA : ∀ ⦃S U⦄, S ⊆ U → A S → A U)
    {i : ι} (hi : i ∈ T) :
    (1 - p) * retainExpectation T p
      (fun S => if i ∈ S ∧ A S ∧ ¬ A (S.erase i) then 1 else 0) =
    retainExpectation T p (fun S => (if i ∈ S then 1 - p else -p) * (if A S then 1 else 0)) := by
  conv_lhs => rw [← Finset.insert_erase hi, retainExpectation_insert (Finset.notMem_erase i T)]
  conv_rhs => rw [← Finset.insert_erase hi, retainExpectation_insert (Finset.notMem_erase i T)]
  unfold retainExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
  have hsub : S ⊆ insert i S := Finset.subset_insert _ _
  by_cases hs : A S
  · have hin := hA hsub hs
    simp [hiS, hs, hin, sub_mul, mul_sub]
  · by_cases hin : A (insert i S)
    · simp [hiS, hs, hin]
      ring
    · simp [hiS, hs, hin]

/-- Finite pivotal-survivor identity for any increasing event, including spanning a target. -/
theorem retainExpectation_pivotal_survivors (T : Finset ι) (p : ℝ)
    (A : Finset ι → Prop) [DecidablePred A] (hA : ∀ ⦃S U⦄, S ⊆ U → A S → A U) :
    (1 - p) * retainExpectation T p (fun S => (pivotalSurvivorCount A S : ℝ)) =
      retainExpectation T p (fun S => ((S.card : ℝ) - p * T.card) * (if A S then 1 else 0)) := by
  rw [retainExpectation_centered_card]
  trans ∑ i ∈ T, (1 - p) * retainExpectation T p
    (fun S => if i ∈ S ∧ A S ∧ ¬ A (S.erase i) then 1 else 0)
  · unfold retainExpectation
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S hS
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    have h : T.filter (fun i => i ∈ S ∧ A S ∧ ¬ A (S.erase i)) =
        S.filter (fun i => A S ∧ ¬ A (S.erase i)) := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hx => hx.2, fun hx => ⟨Finset.mem_powerset.mp hS hx.1, hx⟩⟩
    simp [h, pivotalSurvivorCount]
  · exact Finset.sum_congr rfl fun _ hi => retainExpectation_pivotal_coord T p A hA hi

private theorem retainExpectation_one (T : Finset ι) (p : ℝ) :
    retainExpectation T p (fun _ => 1) = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [retainExpectation]
  | @insert i T hi ih =>
    rw [retainExpectation_insert hi]
    simpa only [mul_one, sub_add_cancel] using ih

private theorem retainExpectation_centered_coord (T : Finset ι) (p : ℝ) (f : Finset ι → ℝ)
    {i : ι} (hi : i ∈ T) :
    retainExpectation T p (fun S => (if i ∈ S then 1 - p else -p) * f S) =
      p * (1 - p) * retainExpectation (T.erase i) p (fun S => f (insert i S) - f S) := by
  conv_lhs => rw [← Finset.insert_erase hi, retainExpectation_insert (Finset.notMem_erase i T)]
  unfold retainExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
  simp only [hiS, ite_false, Finset.mem_insert_self, ite_true]
  ring

/-- The Bernoulli survivor count has mean `p * T.card`. -/
theorem retainExpectation_centered_card_mean (T : Finset ι) (p : ℝ) :
    retainExpectation T p (fun S => (S.card : ℝ) - p * T.card) = 0 := by
  have h := retainExpectation_centered_card T p (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro i hi
  have he := retainExpectation_centered_coord T p (fun _ => 1) hi
  simpa [retainExpectation] using he

/-- The Bernoulli survivor count has variance `T.card * p * (1 - p)`. -/
theorem retainExpectation_centered_card_variance (T : Finset ι) (p : ℝ) :
    retainExpectation T p (fun S => ((S.card : ℝ) - p * T.card) ^ 2) =
      T.card * p * (1 - p) := by
  simp only [pow_two]
  rw [retainExpectation_centered_card]
  have hcoord (i : ι) (hi : i ∈ T) :
      retainExpectation T p (fun S => (if i ∈ S then 1 - p else -p) *
          ((S.card : ℝ) - p * T.card)) = p * (1 - p) := by
    rw [retainExpectation_centered_coord T p _ hi]
    have hdiff : retainExpectation (T.erase i) p
        (fun S => ((insert i S).card - p * T.card) - (S.card - p * T.card)) = 1 := by
      rw [← retainExpectation_one (T.erase i) p]
      unfold retainExpectation
      apply Finset.sum_congr rfl
      intro S hS
      have hiS : i ∉ S := fun h => Finset.notMem_erase i T (Finset.mem_powerset.mp hS h)
      simp only [Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, mul_one]
  rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

private theorem retainExpectation_cauchy_schwarz (T : Finset ι) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (f g : Finset ι → ℝ) :
    retainExpectation T p (fun S => f S * g S) ^ 2 ≤
      retainExpectation T p (fun S => f S ^ 2) * retainExpectation T p (fun S => g S ^ 2) := by
  unfold retainExpectation
  let w (S : Finset ι) := ∏ i ∈ T, if i ∈ S then p else 1 - p
  have hw (S : Finset ι) : 0 ≤ w S :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T.powerset
    (fun S _ => mul_nonneg (hw S) (sq_nonneg (f S)))
    (fun S _ => mul_nonneg (hw S) (sq_nonneg (g S)))
    (fun S _ => le_of_eq (by change (w S * (f S * g S)) ^ 2 = _; ring))

/-- Finite expected recovery-length bound given the pointwise survivor inequality.
For binary views the pointwise hypothesis comes from averaging the affine recovery coset. -/
theorem retainExpectation_recovery_length_le (T : Finset ι) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1)
    (A : Finset ι → Prop) [DecidablePred A] (hA : ∀ ⦃S U⦄, S ⊆ U → A S → A U)
    (d : Finset ι → ℝ)
    (hpoint : ∀ S ⊆ T, A S → 2 * d S ≤ S.card + pivotalSurvivorCount A S) :
    let P := retainExpectation T p (fun S => if A S then 1 else 0)
    2 * retainExpectation T p (fun S => if A S then d S else 0) ≤
      p * T.card * P + (2 - p) / (1 - p) * Real.sqrt (T.card * p * (1 - p) * P * (1 - P)) := by
  let E := retainExpectation T p
  let X (S : Finset ι) := (S.card : ℝ) - p * T.card
  let Y (S : Finset ι) : ℝ := if A S then 1 else 0
  let P := E Y
  let cov := E (fun S => X S * Y S)
  change 2 * E (fun S => if A S then d S else 0) ≤
    p * T.card * P + (2 - p) / (1 - p) * Real.sqrt (T.card * p * (1 - p) * P * (1 - P))
  have hcov : E (fun S => X S * (Y S - P)) = cov := by
    have hmean : E X = 0 := retainExpectation_centered_card_mean T p
    simp only [E, retainExpectation] at hmean
    simp only [E, retainExpectation, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [hmean, zero_mul, sub_zero]
    unfold cov E retainExpectation
    exact Finset.sum_congr rfl fun S _ => mul_assoc _ (X S) (Y S)
  have hvar : E (fun S => (Y S - P) ^ 2) = P * (1 - P) := by
    have he : E (fun _ => 1) = 1 := retainExpectation_one T p
    calc
      E (fun S => (Y S - P) ^ 2) =
          E (fun S => (1 - 2 * P) * Y S + P ^ 2 * 1) := by
        unfold E retainExpectation
        apply Finset.sum_congr rfl
        intro S _
        by_cases hs : A S <;> simp only [Y, hs, ite_true, ite_false] <;> ring
      _ = (1 - 2 * P) * E Y + P ^ 2 * E (fun _ => 1) := by
        unfold E retainExpectation
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro S _; ring)
      _ = _ := by rw [he]; change (1 - 2 * P) * P + P ^ 2 * 1 = _; ring
  have hcs := retainExpectation_cauchy_schwarz T p hp hp'.le X (fun S => Y S - P)
  change E (fun S => X S * (Y S - P)) ^ 2 ≤
    E (fun S => X S ^ 2) * E (fun S => (Y S - P) ^ 2) at hcs
  have hx : E (fun S => X S ^ 2) = T.card * p * (1 - p) :=
    retainExpectation_centered_card_variance T p
  rw [hcov, hx, hvar] at hcs
  have hcovle : cov ≤ Real.sqrt (T.card * p * (1 - p) * P * (1 - P)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [mul_assoc] using hcs
  have hf : E (fun S => (pivotalSurvivorCount A S : ℝ)) = cov / (1 - p) :=
    (eq_div_iff (sub_pos.mpr hp').ne').mpr
      (by rw [mul_comm]; exact retainExpectation_pivotal_survivors T p A hA)
  have hlength : 2 * E (fun S => if A S then d S else 0) ≤
      E (fun S => ((S.card : ℝ) + pivotalSurvivorCount A S) * Y S) := by
    unfold E retainExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    have hw : 0 ≤ ∏ i ∈ T, if i ∈ S then p else 1 - p :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases hs : A S
    · simpa [Y, hs] using hpoint S (Finset.mem_powerset.mp hS) hs
    · simp [Y, hs]
  have hlength' : E (fun S => ((S.card : ℝ) + pivotalSurvivorCount A S) * Y S) =
      p * T.card * P + cov + cov / (1 - p) := by
    rw [← hf]
    simp only [cov, P, E, retainExpectation, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : A S
    · simp only [X, Y, hs, ite_true]
      ring
    · have hzero : pivotalSurvivorCount A S = 0 := by simp [pivotalSurvivorCount, hs]
      simp [Y, hs, hzero]
  rw [hlength'] at hlength
  refine hlength.trans ?_
  rw [show (2 - p) / (1 - p) = 1 + 1 / (1 - p) by
    field_simp [(sub_pos.mpr hp').ne']
    ring]
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, ← add_assoc]
  exact add_le_add (add_le_add_right hcovle _) (div_le_div_of_nonneg_right hcovle (by linarith))

run_cmd do
  for result in #[``retainExpectation, ``retainExpectation_insert, ``retainExpectation_centered_card,
      ``pivotalSurvivorCount, ``retainExpectation_pivotal_coord,
      ``retainExpectation_pivotal_survivors, ``retainExpectation_one,
      ``retainExpectation_centered_coord, ``retainExpectation_centered_card_mean,
      ``retainExpectation_centered_card_variance, ``retainExpectation_cauchy_schwarz,
      ``retainExpectation_recovery_length_le] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport
