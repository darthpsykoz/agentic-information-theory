import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WordScores

/-! Stochastic monotonicity in the active coordinates for the binary testing converse. -/

open InfoTheory Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n : ℕ}

/-- Symmetrize the difference of expectations using two independent output symbols. -/
private theorem row_power_mono (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (f : Z → ℝ) (hf : ∀ a b, W.trans true a / W.trans false a ≤
      W.trans true b / W.trans false b → f a ≤ f b) :
    (∑ a, W.trans false a * f a) ≤ ∑ a, W.trans true a * f a := by
  have pair (a b : Z) :
      W.trans false a * f a * W.trans true b + W.trans true a * (W.trans false b * f b) ≤
      W.trans true a * f a * W.trans false b + W.trans false a * (W.trans true b * f b) := by
    have aux (x y : Z) (h : W.trans true x / W.trans false x ≤
        W.trans true y / W.trans false y) :
        0 ≤ (W.trans true y * W.trans false x - W.trans true x * W.trans false y) *
          (f y - f x) :=
      mul_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ (h₀ x) (h₀ y)).mp h))
        (sub_nonneg.mpr (hf x y h))
    rcases le_total (W.trans true a / W.trans false a)
        (W.trans true b / W.trans false b) with h|h
    · linarith only [aux a b h]
    · linarith only [aux b a h]
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => pair a b
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, W.sum_one, one_mul, mul_one] at h
  linarith only [h]

/-- Activating any one coordinate increases the expected value of a test
monotone in the likelihood ratio at each coordinate. -/
theorem flip_power_mono (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (T : (Fin n → Z) → ℝ)
    (hm : ∀ (i : Fin n) (z : Fin n → Z) (a b : Z),
      W.trans true a / W.trans false a ≤ W.trans true b / W.trans false b →
        T (Function.update z i a) ≤ T (Function.update z i b))
    (S : Finset (Fin n)) (i : Fin n) :
    (∑ z, wordMass W S z * T z) ≤ ∑ z, wordMass W (insert i S) z * T z := by
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi]
  let e := Equiv.funSplitAt i Z
  rw [← Equiv.sum_comp e.symm (fun z => wordMass W S z * T z),
      ← Equiv.sum_comp e.symm (fun z => wordMass W (insert i S) z * T z),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_le_sum fun y _ => ?_
  let x (a : Z) := e.symm (a, y)
  have xi (a : Z) : x a i = a := by simp [x, e, Equiv.funSplitAt_symm_apply]
  have xj (a b : Z) (j : Fin n) (hj : j ≠ i) : x a j = x b j := by
    simp [x, e, Equiv.funSplitAt_symm_apply, hj]
  let p (a : Z) := ∏ j ∈ univ.erase i, W.trans (decide (j ∈ S)) (x a j)
  have split_mass (A : Finset (Fin n)) (hA : ∀ j, j ≠ i → (j ∈ A ↔ j ∈ S)) (a : Z) :
      wordMass W A (x a) * T (x a) = W.trans (decide (i ∈ A)) a * (p a * T (x a)) := by
    change (∏ j, W.trans (decide (j ∈ A)) (x a j)) * _ = _
    rw [← mul_prod_erase univ _ (mem_univ i), xi, mul_assoc]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    simp only [hA j (mem_erase.mp hj).1]
  change (∑ a, wordMass W S (x a) * T (x a)) ≤
      ∑ a, wordMass W (insert i S) (x a) * T (x a)
  simp only [split_mass S (fun _ _ => Iff.rfl),
    split_mass (insert i S) (fun j hj => by simp [hj]), decide_eq_false hi,
    mem_insert_self, decide_true]
  refine row_power_mono W h₀ (fun a => p a * T (x a)) fun a b hab => ?_
  have hp : p a = p b := by
    refine prod_congr rfl fun j hj => ?_
    rw [xj a b j (mem_erase.mp hj).1]
  have hu : Function.update (x a) i b = x b := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, xi]
    · rw [Function.update_of_ne hj, xj a b j hj]
  have h := hm i (x a) a b hab
  rw [hu, show Function.update (x a) i a = x a from by
    simpa only [xi] using Function.update_eq_self i (x a)] at h
  rw [hp]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ => W.nonneg _ _)

run_cmd do
  let result := ``flip_power_mono
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
