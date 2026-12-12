import InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport.FourMessageExchange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! Passing from capped mismatch counts to likelihood-weighted list success. -/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunction.FourMessage

open scoped BigOperators

private theorem cap_le_four (j : ListSize) : j.val + 1 ≤ 4 :=
  Nat.le_trans j.isLt (by decide)

/-- The final score vector on a specified output word. -/
def Tree.scores {S : Type*} [AddMonoidWithOne S] :
    {n : ℕ} → Tree n → (Label → S) → (Fin n → Bool) → Label → S
  | _, .leaf, d, _ => d
  | _, .ask q next, d, y => (next (y 0)).scores (update d q (y 0)) (Fin.tail y)

/-- A score in the selected list, ranked in ascending score order. -/
noncomputable def Tree.listScore {S : Type*} [LinearOrder S] [AddMonoidWithOne S]
    {n : ℕ} (T : Tree n) (j : ListSize) (d : Label → S)
    (y : Fin n → Bool) (i : Fin (j.val + 1)) : S :=
  let s := T.scores d y
  (s ∘ Tuple.sort s) (i.castLE (cap_le_four j))

private theorem cappedCount_eq_ranked {S : Type*} [LinearOrder S]
    (j : ListSize) (d : Label → S) (t : S) :
    cappedCount j t d =
      ∑ i : Fin (j.val + 1),
        if (d ∘ Tuple.sort d) (i.castLE (cap_le_four j)) ≤ t then 1 else 0 := by
  let s := d ∘ Tuple.sort d
  let eligible := Finset.univ.filter fun i => s i ≤ t
  have hmono : Monotone s := Tuple.monotone_sort d
  have hcount : (∑ i : Label, if s i ≤ t then (1 : ℕ) else 0) =
      ∑ i : Label, if d i ≤ t then (1 : ℕ) else 0 :=
    Equiv.sum_comp (Tuple.sort d) (fun i => if d i ≤ t then 1 else 0)
  have hrank (i : Fin (j.val + 1)) :
      s (i.castLE (cap_le_four j)) ≤ t ↔ i.val < eligible.card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i.castLE (cap_le_four j))
      (a := t) hmono).symm
  have hshort : (∑ i : Fin (j.val + 1), if s (i.castLE (cap_le_four j)) ≤ t then (1 : ℕ) else 0) =
      ∑ i : Fin (j.val + 1), if i.val < eligible.card then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [hrank i]
  change min (j.val + 1) (∑ i : Label, if d i ≤ t then 1 else 0) =
    ∑ i : Fin (j.val + 1), if s (i.castLE (cap_le_four j)) ≤ t then 1 else 0
  rw [← hcount, hshort]
  simp only [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt, eligible]

private theorem Tree.value_eq_ranked {S : Type*} [LinearOrder S] [AddMonoidWithOne S]
    {n : ℕ} (T : Tree n) (j : ListSize) (d : Label → S) (t : S) :
    T.value j t d = ∑ y : Fin n → Bool, ∑ i : Fin (j.val + 1),
      if T.listScore j d y i ≤ t then 1 else 0 := by
  induction T generalizing d with
  | leaf =>
    simp only [Tree.value, Fintype.sum_unique]
    rw [cappedCount_eq_ranked]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  | @ask n q next ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fintype.sum_bool, Tree.value]
    rw [ih false, ih true]
    simp only [Tree.listScore, Tree.scores, Fin.cons_zero, Fin.tail_cons]
    exact add_comm _ _

/-- Sort both equally sized populations. Cumulative count dominance makes the
sorted scores of the dominating population pointwise no larger. -/
private theorem reward_le_of_cutoffs {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (r : ℝ → ℝ) (hr : Antitone r)
    (h : ∀ t, (∑ i, if x i ≤ t then (1 : ℕ) else 0) ≤
      ∑ i, if y i ≤ t then 1 else 0) :
    ∑ i, r (x i) ≤ ∑ i, r (y i) := by
  let e := (Fintype.equivFin ι).symm
  let order (f : ι → ℝ) := (Tuple.sort (f ∘ e)).trans e
  have hmono (f : ι → ℝ) : Monotone (f ∘ order f) := Tuple.monotone_sort (f ∘ e)
  have hcount (t : ℝ) :
      (Finset.univ.filter fun i => x (order x i) ≤ t).card ≤
      (Finset.univ.filter fun i => y (order y i) ≤ t).card := by
    have hx := Equiv.sum_comp (order x) (fun i => if x i ≤ t then (1 : ℕ) else 0)
    have hy := Equiv.sum_comp (order y) (fun i => if y i ≤ t then (1 : ℕ) else 0)
    simpa only [Finset.sum_boole, Nat.cast_id] using hx.trans_le ((h t).trans_eq hy.symm)
  have hpoint (i : Fin (Fintype.card ι)) : y (order y i) ≤ x (order x i) := by
    apply (Tuple.lt_card_le_iff_apply_le_of_monotone (hmono y)).mp
    exact ((Tuple.lt_card_le_iff_apply_le_of_monotone (hmono x)).mpr le_rfl).trans_le
      (hcount (x (order x i)))
  calc
    ∑ i, r (x i) = ∑ i, r (x (order x i)) := (Equiv.sum_comp (order x) (r ∘ x)).symm
    _ ≤ ∑ i, r (y (order y i)) := Finset.sum_le_sum fun i _ => hr (hpoint i)
    _ = ∑ i, r (y i) := Equiv.sum_comp (order y) (r ∘ y)

/-- Any admissible tree maximizes total reward over the lowest scoring labels
at the leaves for every nonincreasing score reward. -/
theorem fourMessage_reward_optimal {n : ℕ} {d : Label → ℝ} (j : ListSize)
    (G T : Tree n) (hG : G.greedy j d) (r : ℝ → ℝ) (hr : Antitone r) :
    (∑ y, ∑ i, r (T.listScore j d y i)) ≤ ∑ y, ∑ i, r (G.listScore j d y i) := by
  let x (k : (Fin n → Bool) × Fin (j.val + 1)) := T.listScore j d k.1 k.2
  let y (k : (Fin n → Bool) × Fin (j.val + 1)) := G.listScore j d k.1 k.2
  have h t : (∑ i, if x i ≤ t then (1 : ℕ) else 0) ≤ ∑ i, if y i ≤ t then 1 else 0 := by
    simpa only [Fintype.sum_prod_type, x, y, ← Tree.value_eq_ranked] using
      fourMessage_threshold_optimal j G T hG t
  simpa only [Fintype.sum_prod_type, x, y] using reward_le_of_cutoffs x y r hr h

/-- Bayes list success in score coordinates. With `z = p/(1-p)` the leaf
mass of a listed label with score `s` is `(1-p)^n * z^s`. The common factor
is omitted here. -/
theorem fourMessage_likelihood_optimal {n : ℕ} {d : Label → ℝ} {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) (j : ListSize)
    (G T : Tree n) (hG : G.greedy j d) :
    (∑ y, ∑ i, z ^ T.listScore j d y i) ≤ ∑ y, ∑ i, z ^ G.listScore j d y i :=
  fourMessage_reward_optimal j G T hG (fun s => z ^ s)
    (fun _ _ hs => Real.rpow_le_rpow_of_exponent_ge hz hz' hs)

run_cmd do
  for decl in [``fourMessage_reward_optimal, ``fourMessage_likelihood_optimal] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.BscFeedbackReliabilityFunction.FourMessage
