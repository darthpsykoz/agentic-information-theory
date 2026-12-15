module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

/-! Finite sampling identities for the sparse constant-composition comparison.
Restricting a uniform permutation to any fixed set of coordinates gives a
uniform injection. Products supported on the active positions can then be
summed just over injections into those positions. -/

public section

open Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {n : ℕ}

/-- Average a function of a restricted permutation by summing over injections.
The two ways of computing the double sum use transitivity and invariance
under postcomposition, respectively. -/
theorem perm_restriction_mean (T : Finset (Fin n)) (g : (↥T ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), g ((Function.Embedding.subtype (· ∈ T)).trans σ.toEmbedding)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ u : (↥T ↪ Fin n), g u) / (n.descFactorial T.card : ℝ) := by
  let e : (↥T ↪ Fin n) := Function.Embedding.subtype (· ∈ T)
  let L (u : ↥T ↪ Fin n) (σ : Equiv.Perm (Fin n)) := g (u.trans σ.toEmbedding)
  have horbit (u : ↥T ↪ Fin n) : (∑ σ, L u σ) = ∑ σ, L e σ := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair e u e.injective u.injective
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    apply congrArg g
    apply DFunLike.ext
    intro i
    change σ (u i) = σ (τ (e i))
    rw [hτ]
  have hinv (σ : Equiv.Perm (Fin n)) : (∑ u, L u σ) = ∑ u, g u :=
    Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl ↥T) σ) _ _ fun _ => rfl
  have hc : Fintype.card (↥T ↪ Fin n) = n.descFactorial T.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  have h₁ : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h₂ : (n.descFactorial T.card : ℝ) ≠ 0 := by
    let : Nonempty (↥T ↪ Fin n) := ⟨e⟩
    rw [← hc]
    exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_div_iff h₁ h₂]
  calc
    _ = ∑ u : (↥T ↪ Fin n), ∑ σ, L u σ := by
      simp_rw [horbit, sum_const, card_univ, nsmul_eq_mul, hc]
      exact mul_comm _ _
    _ = _ := by
      rw [sum_comm]
      simp_rw [hinv, sum_const, card_univ, nsmul_eq_mul]
      exact mul_comm _ _

/-- Sampling without replacement. A term visiting the complement of A
vanishes. The normalizer still counts injections into all n positions. -/
theorem perm_tensor_mean (T A : Finset (Fin n)) (f : ↥T → Fin n → ℝ)
    (hf : ∀ i j, j ∉ A → f i j = 0) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : T, f i (σ i)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ u : (↥T ↪ ↥A), ∏ i : T, f i (u i : Fin n)) / (n.descFactorial T.card : ℝ) := by
  refine (perm_restriction_mean T (fun u => ∏ i : T, f i (u i))).trans ?_
  apply congrArg (fun x : ℝ => x / (n.descFactorial T.card : ℝ))
  symm
  let e (u : ↥T ↪ ↥A) := u.trans (Function.Embedding.subtype (· ∈ A))
  have he : Function.Injective e := by
    intro u v huv
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    exact DFunLike.congr_fun huv i
  refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
  intro u hu
  by_cases h : ∀ i, u i ∈ A
  · exact (hu ⟨u.codRestrict (↑A) h, rfl⟩).elim
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (hf i (u i) hi)

/-- Sampling with replacement. Functions into A include every potentially
nonzero term in the product expansion. -/
theorem iid_tensor_mean (T A : Finset (Fin n)) (f : ↥T → Fin n → ℝ)
    (hf : ∀ i j, j ∉ A → f i j = 0) :
    (∏ i : T, ((∑ j : Fin n, f i j) / n)) =
      (∑ u : (↥T → ↥A), ∏ i : T, f i (u i : Fin n)) / (n : ℝ)^T.card := by
  have h (i : T) : (∑ j : Fin n, f i j) = ∑ j : A, f i j := by
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    exact fun j hj => hf i j (fun h => hj ⟨⟨j, h⟩, rfl⟩)
  simp_rw [h]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_coe,
    Fintype.prod_sum (fun i : T => fun j : A => f i j)]

run_cmd do
  for result in #[``perm_restriction_mean, ``perm_tensor_mean, ``iid_tensor_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
