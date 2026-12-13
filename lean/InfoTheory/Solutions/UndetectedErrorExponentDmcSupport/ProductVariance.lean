import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Product

/-! # Bounded differences for finite product laws

Condition on the first coordinate and use the variance decomposition. The
conditional means differ by at most the oscillation in that coordinate.
-/

namespace InfoTheory.Solutions.UndetectedErrorExponentDmcSupport

open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
open scoped BigOperators

private theorem weighted_centered_sq_eq {S : Type*} [Fintype S] (p f : S → ℝ)
    (hp : ∑ a, p a = 1) :
    ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 =
      (∑ a, p a * f a ^ 2) - (∑ a, p a * f a) ^ 2 := by
  let m := ∑ b, p b * f b
  change ∑ a, p a * (f a - m) ^ 2 = (∑ a, p a * f a ^ 2) - m ^ 2
  simp_rw [show ∀ a, p a * (f a - m) ^ 2 =
      p a * f a ^ 2 - (p a * f a) * (2 * m) + p a * m ^ 2 by intro a; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  change (∑ a, p a * f a ^ 2) - m * (2 * m) + m ^ 2 = _
  ring

variable {Y : Type*} [Fintype Y] {n : ℕ}

private theorem pmean_centered_sq_eq {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (f : (Fin n → Y) → ℝ) :
    pmean q (fun y => (f y - pmean q f) ^ 2) =
      pmean q (fun y => f y ^ 2) - (pmean q f) ^ 2 :=
  weighted_centered_sq_eq (pmass q) f (pmass_sum hq)

private theorem pmean_cons (q : Fin (n + 1) → Y → ℝ) (f : (Fin (n + 1) → Y) → ℝ) :
    pmean q f = ∑ b, q 0 b * pmean (fun k => q k.succ) (fun z => f (Fin.cons b z)) := by
  rw [pmean_split 0]
  simp only [Fin.succAbove_zero, Fin.insertNth_zero', pmean, pmass, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by ring

/-- A function of independent finite coordinates with oscillation at most
`B` per coordinate has variance at most `n * B^2`. -/
theorem pmean_variance_le_of_coordinate_oscillation {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (f : (Fin n → Y) → ℝ) {B : ℝ}
    (hosc : ∀ (k : Fin n) y z, (∀ j, j ≠ k → y j = z j) → |f y - f z| ≤ B) :
    pmean q (fun y => (f y - pmean q f) ^ 2) ≤ n * B ^ 2 := by
  induction n with
  | zero =>
    let e : Fin 0 → Y := fun k => k.elim0
    have he (y : Fin 0 → Y) : f y = f e := congrArg f (Subsingleton.elim y e)
    have hm : pmean q f = f e :=
      (congrArg (pmean q) (funext he)).trans (pmean_const hq (f e))
    have hz : (fun y => (f y - pmean q f) ^ 2) = fun _ => 0 := by
      funext y
      rw [he y, hm]
      norm_num
    rw [hz, pmean_const hq]
    simp
  | succ n ih =>
    let q' : Fin n → Y → ℝ := fun k => q k.succ
    let sectionValue (b : Y) (z : Fin n → Y) := f (Fin.cons b z)
    let m (b : Y) := pmean q' (sectionValue b)
    have hq' : IsLaw q' := ⟨fun k => hq.1 k.succ, fun k => hq.2 k.succ⟩
    have hmean : pmean q f = ∑ b, q 0 b * m b := pmean_cons q f
    have hcond (b : Y) :
        pmean q' (fun z => sectionValue b z ^ 2) - m b ^ 2 ≤ n * B ^ 2 := by
      rw [← pmean_centered_sq_eq hq' (sectionValue b)]
      apply ih hq' (sectionValue b)
      intro k y z hyz
      apply hosc k.succ
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact hyz j (fun h => hj (congrArg Fin.succ h))
    have hdist (a b : Y) : |m a - m b| ≤ B := by
      change |pmean q' (sectionValue a) - pmean q' (sectionValue b)| ≤ B
      rw [← pmean_sub, abs_le]
      have hpoint (z : Fin n → Y) : |sectionValue a z - sectionValue b z| ≤ B := by
        apply hosc 0
        intro j hj
        cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j => rfl
      constructor
      · rw [← pmean_const hq' (-B)]
        exact pmean_mono hq' fun z => (abs_le.mp (hpoint z)).1
      · rw [← pmean_const hq' B]
        exact pmean_mono hq' fun z => (abs_le.mp (hpoint z)).2
    have hglobal (a : Y) : |m a - ∑ b, q 0 b * m b| ≤ B := by
      have hm : m a - ∑ b, q 0 b * m b = ∑ b, q 0 b * (m a - m b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2 0, one_mul]
      rw [hm, abs_le]
      constructor
      · rw [← one_mul (-B), ← hq.2 0, Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_le.mp (hdist a b)).1 (hq.1 0 b)
      · rw [← one_mul B, ← hq.2 0, Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_le.mp (hdist a b)).2 (hq.1 0 b)
    have hbetween : (∑ b, q 0 b * m b ^ 2) - (∑ b, q 0 b * m b) ^ 2 ≤ B ^ 2 := by
      rw [← weighted_centered_sq_eq (q 0) m (hq.2 0), ← one_mul (B ^ 2),
        ← hq.2 0, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hq.1 0 b)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hglobal b) 2)
    have hwithin := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) fun b _ =>
      mul_le_mul_of_nonneg_left (hcond b) (hq.1 0 b)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2 0, one_mul] at hwithin
    rw [pmean_centered_sq_eq hq, hmean, pmean_cons q (fun y => f y ^ 2), Nat.cast_succ]
    change (∑ b, q 0 b * pmean q' (fun z => sectionValue b z ^ 2)) -
      (∑ b, q 0 b * m b) ^ 2 ≤ _
    linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.Solutions.UndetectedErrorExponentDmcSupport
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if namespaceName.isPrefixOf (Lean.privateToUserName name) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no declarations."
  logInfo m!"Axiom guard passed for {checked} declarations."

end InfoTheory.Solutions.UndetectedErrorExponentDmcSupport
