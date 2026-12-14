import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Multilinear Boolean degree and its behavior under discrete derivatives. -/

open Finset Matrix

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- A square-free monomial of the algebraic normal form. -/
def monomial {n : ℕ} (S : Finset (Fin n)) (z : Word n) : ZMod 2 :=
  ∏ i ∈ S, z i

/-- Degree at most `d` means a linear combination of the square-free monomials
of degree at most `d`, viewed as functions on the binary cube. -/
def booleanDegreeSpace (n d : ℕ) : Submodule (ZMod 2) (Word n → ZMod 2) :=
  Submodule.span (ZMod 2) (monomial '' {S : Finset (Fin n) | S.card ≤ d})

def booleanDerivative {n : ℕ} (t : Word n) : (Word n → ZMod 2) →ₗ[ZMod 2] (Word n → ZMod 2) where
  toFun := fun g z => g z + g (z+t)
  map_add' := by intros; ext z; simp only [Pi.add_apply]; ring
  map_smul' := by intros; ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem binary_add_self (b : ZMod 2) : b+b = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem derivative_monomial_expand {n : ℕ} (S : Finset (Fin n)) (t : Word n) :
    booleanDerivative t (monomial S) =
      ∑ A ∈ S.powerset.erase S, (∏ i ∈ S \ A, t i) • monomial A := by
  classical
  ext z
  change monomial S z + monomial S (z+t) =
    (∑ A ∈ S.powerset.erase S, (∏ i ∈ S \ A, t i) • monomial A) z
  simp only [monomial, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_add]
  have he := Finset.sum_erase_add (s := S.powerset)
    (fun A => (∏ i ∈ A, z i) * ∏ i ∈ S \ A, t i) (by simp : S ∈ S.powerset)
  rw [← he, sdiff_self]
  change _ + (_ + (∏ i ∈ S, z i) * (∏ i ∈ (∅ : Finset (Fin n)), t i)) = _
  rw [prod_empty, mul_one]
  simp_rw [mul_comm (∏ i ∈ S \ _, t i)]
  rw [add_left_comm, binary_add_self, add_zero]

/-- The derivative lowers the one-sided degree by one, with natural subtraction
handling the constant case. -/
theorem booleanDerivative_maps_degree {n d : ℕ} (t : Word n) {g : Word n → ZMod 2}
    (hg : g ∈ booleanDegreeSpace n d) :
    booleanDerivative t g ∈ booleanDegreeSpace n (d-1) := by
  classical
  apply Submodule.span_induction (p := fun f _ => booleanDerivative t f ∈ booleanDegreeSpace n (d-1))
    _ _ _ _ hg
  · rintro _ ⟨S,hS,rfl⟩
    rw [derivative_monomial_expand]
    apply Submodule.sum_mem
    intro A hA
    obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp hA
    have hcard := Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hsub) hne)
    exact (booleanDegreeSpace n (d-1)).smul_mem _
      (Submodule.subset_span ⟨A, by have hs : S.card ≤ d := hS; change A.card ≤ d-1; omega, rfl⟩)
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a f _ hf
    rw [map_smul]
    exact Submodule.smul_mem _ a hf

/-- Constant rows have exactly zero derivative. -/
theorem booleanDerivative_degree_zero {n : ℕ} (t : Word n) {g : Word n → ZMod 2}
    (hg : g ∈ booleanDegreeSpace n 0) : booleanDerivative t g = 0 := by
  classical
  apply Submodule.span_induction (p := fun f _ => booleanDerivative t f = 0) _ _ _ _ hg
  · rintro _ ⟨S,hS,rfl⟩
    have hcard : S.card ≤ 0 := hS
    have hS₀ : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [derivative_monomial_expand, hS₀]
  · simp
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro a f _ hf
    simp [map_smul, hf]

/-- The real sign corresponding to an element of the binary field. -/
def binarySign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem binarySign_sq (b : ZMod 2) : binarySign b ^ 2 = 1 := by
  unfold binarySign
  split <;> norm_num

private theorem binary_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  exact h.imp (fun h => (ZMod.val_eq_zero b).mp h)
    (fun h => (ZMod.val_injective 2) (h.trans (by decide)))

theorem binarySign_add (a b : ZMod 2) : binarySign (a+b) = binarySign a * binarySign b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases b with rfl | rfl <;>
    simp [binarySign,h]

theorem booleanDerivative_sign {n : ℕ} (g : Word n → ZMod 2) (t z : Word n) :
    binarySign (booleanDerivative t g z) = binarySign (g z) * binarySign (g (z+t)) :=
  binarySign_add _ _

/-- The normalized Walsh character prior to converting to Euclidean coordinates. -/
def walshCharacter {n : ℕ} (a z : Word n) : ℝ := binarySign (dotProduct a z)

private def affineMap (n : ℕ) : (ZMod 2 × Word n) →ₗ[ZMod 2] (Word n → ZMod 2) where
  toFun := fun p z => p.1 + dotProduct p.2 z
  map_add' := by
    intro x y
    ext z
    change x.1+y.1 + dotProduct (x.2+y.2) z = (x.1+dotProduct x.2 z)+(y.1+dotProduct y.2 z)
    rw [add_dotProduct]
    ring
  map_smul' := by
    intro c p
    ext z
    change c*p.1 + dotProduct (c • p.2) z = c*(p.1+dotProduct p.2 z)
    rw [smul_dotProduct, smul_eq_mul]
    ring

theorem degree_one_scalar_sign_character {n : ℕ} {g : Word n → ZMod 2}
    (hg : g ∈ booleanDegreeSpace n 1) :
    ∃ (c : ZMod 2) (a : Word n), ∀ z, binarySign (g z) = binarySign c * walshCharacter a z := by
  classical
  have hlem : booleanDegreeSpace n 1 ≤ (affineMap n).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S,hS,rfl⟩
    have hcard : S.card ≤ 1 := hS
    rcases Nat.eq_zero_or_pos S.card with hc | hc
    · rw [Finset.card_eq_zero.mp hc]
      refine ⟨(1,0), ?_⟩
      ext z
      simp [affineMap, monomial]
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      rw [hi]
      refine ⟨(0, Pi.single i 1), ?_⟩
      ext z
      change 0 + dotProduct (Pi.single i 1) z = monomial {i} z
      simp only [zero_add, monomial, prod_singleton, dotProduct]
      rw [sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
  obtain ⟨⟨c,a⟩,ha⟩ := hlem hg
  refine ⟨c,a,fun z => ?_⟩
  rw [← ha]
  exact binarySign_add _ _

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
