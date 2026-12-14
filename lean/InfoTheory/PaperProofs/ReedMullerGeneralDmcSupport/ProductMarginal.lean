import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.JointProjection

/-! Exact product marginals on subspaces of dimension at most the RM order. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private theorem mul_coordinate_mem {n r : ℕ} {f : Point n → ZMod 2}
    (hf : f ∈ reedMullerCode n r) (i : Fin n) :
    (fun x => f x * x i) ∈ reedMullerCode n (r + 1) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    apply Submodule.subset_span
    refine ⟨insert i S, (card_insert_le _ _).trans (Nat.add_le_add_right hS 1), ?_⟩
    funext x
    unfold rmMonomial
    by_cases hi : i ∈ S
    · rw [insert_eq_of_mem hi]
      rw [← prod_erase_mul _ _ hi]
      have hBit : ∀ b : ZMod 2, b * b = b := by decide
      simp only [mul_assoc, hBit]
    · rw [prod_insert hi, mul_comm]
  · change (fun x : Point n => (0 : ZMod 2) * x i) ∈ reedMullerCode n (r + 1)
    have he : (fun x : Point n => (0 : ZMod 2) * x i) = 0 := by
      funext x
      exact zero_mul _
    rw [he]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    exact (show (fun x => (f x + g x) * x i) = (fun x => f x * x i) + (fun x => g x * x i) by
      funext x; exact add_mul _ _ _) ▸ (reedMullerCode n (r + 1)).add_mem hf hg
  · intro a f _ hf
    exact (show (fun x => (a * f x) * x i) = a • (fun x => f x * x i) by
      funext x; exact mul_assoc _ _ _) ▸ (reedMullerCode n (r + 1)).smul_mem a hf

private theorem word_indicator_on_sites {n : ℕ} (a : Point n) (S : Finset (Fin n)) :
    (fun x => ∏ i ∈ S, (1 + a i + x i)) ∈ reedMullerCode n S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      apply Submodule.subset_span
      exact ⟨∅, by simp, by funext x; simp [rmMonomial]⟩
  | insert i S hi ih =>
      rw [card_insert_of_notMem hi]
      let f (x : Point n) := ∏ j ∈ S, (1 + a j + x j)
      have hLin : (fun x => f x * x i) ∈ reedMullerCode n (S.card + 1) := mul_coordinate_mem ih i
      have hConst := (reedMullerCode n (S.card + 1)).smul_mem (1 + a i) (reedMullerCode_mono n (by omega) ih)
      have he : (fun x => ∏ j ∈ insert i S, (1 + a j + x j)) =
          (1 + a i) • f + (fun x => f x * x i) := by
        funext x
        rw [prod_insert hi]
        change (1 + a i + x i) * f x = (1 + a i) * f x + f x * x i
        ring
      rw [he]
      exact (reedMullerCode n (S.card + 1)).add_mem hConst hLin

/-- When the order reaches the dimension, every binary word is in the frozen
Reed–Muller code. The proof expands the point indicators in its span. -/
theorem reedMullerCode_eq_top_of_dimension_le {n r : ℕ} (hn : n ≤ r) :
    reedMullerCode n r = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro f _
  have hInd (a : Point n) :
      (fun x : Point n => if x = a then (1 : ZMod 2) else 0) ∈ reedMullerCode n r := by
    have hS : (univ : Finset (Fin n)).card ≤ r := by simpa using hn
    have h := reedMullerCode_mono n hS (word_indicator_on_sites a univ)
    suffices (fun x => ∏ i : Fin n, (1 + a i + x i)) =
        (fun x => if x = a then (1 : ZMod 2) else 0) by rwa [this] at h
    funext x
    have hBit : ∀ b : ZMod 2, 1 + b + b = 1 := by decide
    have hOpp : ∀ b c : ZMod 2, b ≠ c → 1 + b + c = 0 := by decide
    by_cases h : x = a
    · subst x
      simp [hBit]
    · rw [ite_eq_right h]
      have hz : ∃ i, x i ≠ a i := by
        by_contra! hSame
        exact h (funext hSame)
      obtain ⟨i, hi⟩ := hz
      exact prod_eq_zero (mem_univ i) (hOpp _ _ hi.symm)
  have hSum : (∑ a : Point n, f a • (fun x : Point n => if x = a then (1 : ZMod 2) else 0)) = f := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [← hSum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (f a) (hInd a)

/-- The one-site joint law of a uniform binary input and its channel output. -/
noncomputable def uniformJointSiteLaw {k : ℕ} (W : DMC Bool (Fin k)) :
    ProbDist (ZMod 2 × Fin k) where
  pmf z := (1 / 2) * W.trans (decide (z.1 = 1)) z.2
  nonneg z := mul_nonneg (by norm_num) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _a : ZMod 2, (1 : ℝ) / 2 := by
        apply sum_congr rfl
        intro a _
        change (∑ y : Fin k, (1 : ℝ) / 2 * W.trans (decide (a = 1)) y) = 1 / 2
        rw [← mul_sum, W.sum_one, mul_one]
      _ = 1 := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; norm_num

private theorem full_order_joint_product {n r k : ℕ} (W : DMC Bool (Fin k)) (hn : n ≤ r)
    (f : Point n → ZMod 2) (y : Point n → Fin k) :
    jointRestrictionProbability (r := r) W (Set.univ : Set (Point n)) f y =
      ∏ x, (uniformJointSiteLaw W).pmf (f x, y x) := by
  classical
  let code := reedMullerCode n r
  have hTop : code = ⊤ := reedMullerCode_eq_top_of_dimension_le hn
  have hf : f ∈ code := by rw [hTop]; exact Submodule.mem_top
  have hc :
      Nat.card {c : reedMullerCode n r | ∀ x ∈ (Set.univ : Set (Point n)), c.val x = f x} = 1 := by
    let u : Unique {c : reedMullerCode n r | ∀ x ∈ (Set.univ : Set (Point n)), c.val x = f x} :=
      ⟨⟨⟨⟨f, hf⟩, fun _ _ => rfl⟩⟩, fun c => Subtype.ext
        (Subtype.ext (funext fun x => c.property x (Set.mem_univ _)))⟩
    exact Nat.card_unique
  have hSize : Nat.card (reedMullerCode n r) = 2 ^ Fintype.card (Point n) := by
    let e : code ≃ (Point n → ZMod 2) :=
      ⟨Subtype.val, fun f => ⟨f, hTop.symm ▸ Submodule.mem_top⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [jointRestrictionProbability_eq_fiber_product, hc, hSize]
  simp only [prod_filter, Set.mem_univ, ite_true, uniformJointSiteLaw, prod_mul_distrib,
    prod_const, card_univ, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_div_pow]

/-- Every subspace whose dimension is at most the order has the exact
independent uniform-input joint marginal of the same DMC. -/
theorem jointRestrictionProbability_eq_product {m r k : ℕ} (W : DMC Bool (Fin k))
    (U : Submodule (ZMod 2) (Point m)) (hU : Module.finrank (ZMod 2) U ≤ r)
    (f : Point m → ZMod 2) (y : Point m → Fin k) :
    jointRestrictionProbability (r := r) W (↑U : Set (Point m)) f y =
      (by classical exact ∏ x : U, (uniformJointSiteLaw W).pmf (f x, y x)) := by
  classical
  let e : Point (Module.finrank (ZMod 2) U) ≃ₗ[ZMod 2] U :=
    (Module.finBasis (ZMod 2) U).equivFun.symm
  rw [jointRestrictionProbability_eq_lowerDimension W e, full_order_joint_product W hU]
  exact e.toEquiv.prod_comp (fun x : U => (uniformJointSiteLaw W).pmf (f x, y x))

run_cmd do
  for result in #[``reedMullerCode_eq_top_of_dimension_le, ``jointRestrictionProbability_eq_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
