import InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport.RestrictionGluing

/-! Marginalizing the joint Reed–Muller word and memoryless channel output. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open scoped BigOperators
open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport (jointRestrictionMass jointRestrictionMass_mul)

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- The probability of the indicated joint restriction, defined by summing
the full law over all ambient codewords and observations. -/
noncomputable def jointRestrictionProbability {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) : ℝ := by
  classical
  exact (1 / (Nat.card (reedMullerCode m r) : ℝ)) *
    ∑ c : reedMullerCode m r, if ∀ i ∈ S, c.val i = f i then
      ∑ z : Point m → Fin k, if ∀ i ∈ S, z i = y i then
        ∏ i, W.trans (decide (c.val i = 1)) (z i) else 0
      else 0

private theorem sum_output_restriction {m k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (c : Point m → ZMod 2) (y : Point m → Fin k) :
    (by
      classical
      exact ∑ z : Point m → Fin k, if ∀ i ∈ S, z i = y i then
        ∏ i, W.trans (decide (c i = 1)) (z i) else 0) =
      (by
        classical
        exact ∏ i ∈ univ.filter (· ∈ S), W.trans (decide (c i = 1)) (y i)) := by
  classical
  let w := fun (i : Point m) (b : Fin k) => W.trans (decide (c i = 1)) b
  calc
    _ = ∑ z : Point m → Fin k, ∏ i, if i ∈ S → z i = y i then w i (z i) else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [Fintype.prod_ite_zero]
    _ = ∏ i, ∑ b : Fin k, if i ∈ S → b = y i then w i b else 0 :=
      (Fintype.prod_sum (fun i b => if i ∈ S → b = y i then w i b else 0)).symm
    _ = _ := by
      rw [prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [hi, true_implies, ite_true, sum_ite_eq', mem_univ, w]
      · simp only [hi, false_implies, ite_true, ite_false, w, W.sum_one]

/-- Lemma 1(2). Marginalization over all off-set output coordinates
gives exactly the fiber cardinality times the restricted likelihood. -/
theorem jointRestrictionProbability_eq_mass {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) :
    jointRestrictionProbability (r := r) W S f y = jointRestrictionMass (r := r) W S f y := by
  classical
  let F := fun c : reedMullerCode m r => ∀ i ∈ S, c.val i = f i
  let w := ∏ i ∈ univ.filter (· ∈ S), W.trans (decide (f i = 1)) (y i)
  have hsum (c : reedMullerCode m r) :
      (if F c then
        ∑ z : Point m → Fin k, if ∀ i ∈ S, z i = y i then
          ∏ i, W.trans (decide (c.val i = 1)) (z i) else 0
        else 0) = (if F c then 1 else 0) * w := by
    split_ifs with h
    · rw [sum_output_restriction, one_mul]
      exact prod_congr rfl fun i hi => by rw [h i (mem_filter.mp hi).2]
    · rw [zero_mul]
  have hcard : (∑ c : reedMullerCode m r, if F c then (1 : ℝ) else 0) =
      (Nat.card {c : reedMullerCode m r | F c} : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  change (1 / (Nat.card (reedMullerCode m r) : ℝ)) * (∑ c : reedMullerCode m r,
    if F c then ∑ z : Point m → Fin k, if ∀ i ∈ S, z i = y i then
      ∏ i, W.trans (decide (c.val i = 1)) (z i) else 0 else 0) =
    (Nat.card {c : reedMullerCode m r | F c} : ℝ) /
      (Nat.card (reedMullerCode m r) : ℝ) * w
  simp_rw [hsum]
  rw [← sum_mul, hcard]
  ring

/-- The restricted law as a fiber cardinality times a finite product. -/
theorem jointRestrictionProbability_eq_fiber_product {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) :
    jointRestrictionProbability (r := r) W S f y =
      (by classical exact
        (Nat.card {c : reedMullerCode m r | ∀ x ∈ S, c.val x = f x} : ℝ) /
          (Nat.card (reedMullerCode m r) : ℝ) *
          ∏ x ∈ univ.filter (· ∈ S), W.trans (decide (f x = 1)) (y x)) :=
  jointRestrictionProbability_eq_mass W S f y

/-- The compatible joint atoms satisfy the conditional factorization
in Lemma 1(3) on every intersection atom of positive probability. -/
theorem jointRestriction_conditional_factorization {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k)
    (hp : 0 < jointRestrictionProbability (r := r) W ((↑U : Set _) ∩ ↑V) f y) :
    jointRestrictionProbability (r := r) W ((↑U : Set _) ∪ ↑V) f y /
        jointRestrictionProbability (r := r) W ((↑U : Set _) ∩ ↑V) f y =
      (jointRestrictionProbability (r := r) W (↑U : Set _) f y /
        jointRestrictionProbability (r := r) W ((↑U : Set _) ∩ ↑V) f y) *
      (jointRestrictionProbability (r := r) W (↑V : Set _) f y /
        jointRestrictionProbability (r := r) W ((↑U : Set _) ∩ ↑V) f y) := by
  simp only [jointRestrictionProbability_eq_mass] at hp ⊢
  rw [div_mul_div_comm, jointRestrictionMass_mul]
  field_simp

run_cmd do
  for result in #[``jointRestrictionProbability, ``jointRestrictionProbability_eq_mass,
      ``jointRestriction_conditional_factorization, ``jointRestrictionProbability_eq_fiber_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
