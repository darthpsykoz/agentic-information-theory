import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matching sums of a joint-frequency matrix. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

private theorem sum_eq_of_swap {q : ℕ} (M : Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) {i j c d : Fin q} (hij : i ≠ j)
    (hp : p i = c) (hp' : p j = d)
    (hflat : ∀ π : Equiv.Perm (Fin q), ∑ r, M r (π r) = 1 / (q : ℝ)) :
    M i c - M i d = M j c - M j d := by
  let p' := (Equiv.swap i j).trans p
  let S := (univ.erase i).erase j
  have hsum (π : Equiv.Perm (Fin q)) :
      (∑ r, M r (π r)) = M i (π i) + M j (π j) + ∑ r ∈ S, M r (π r) := by
    have hi := Finset.sum_erase_add univ (fun r => M r (π r)) (mem_univ i)
    have hj := Finset.sum_erase_add (univ.erase i) (fun r => M r (π r))
      (Finset.mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
    dsimp [S]
    linarith
  have heq : (∑ r ∈ S, M r (p' r)) = ∑ r ∈ S, M r (p r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrj := (Finset.mem_erase.mp hr).1
    have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [p', Equiv.swap_apply_of_ne_of_ne hri hrj]
  have h₁ := (hflat p).symm.trans (hsum p)
  have h₂ := (hflat p').symm.trans (hsum p')
  rw [hp, hp'] at h₁
  rw [heq] at h₂
  simp [p', hp, hp'] at h₂
  simp only [one_div] at h₁
  linarith

/-- Lemma 1. A matrix with uniform row and column marginals and no matching
sum larger than the baseline has uniform entries. -/
theorem matrix_eq_uniform_of_perm_sum_le (q : ℕ) (hq : 2 ≤ q)
    (M : Fin q → Fin q → ℝ)
    (hrow : ∀ i, ∑ j, M i j = 1 / (q : ℝ))
    (hcol : ∀ j, ∑ i, M i j = 1 / (q : ℝ))
    (hmatch : ∀ π : Equiv.Perm (Fin q), ∑ i, M i (π i) ≤ 1 / (q : ℝ)) :
    ∀ i j, M i j = 1 / (q : ℝ) ^ 2 := by
  let : NeZero q := ⟨by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hflat (p : Equiv.Perm (Fin q)) : (∑ i, M i (p i)) = 1 / (q : ℝ) := by
    let total (c : Fin q) : ℝ := ∑ i, M i (p i + c)
    have hbound (c : Fin q) : total c ≤ 1 / (q : ℝ) := by
      simpa [total, add_comm] using hmatch (p.trans (Equiv.addLeft c))
    have hsum : ∑ c, (1 / (q : ℝ) - total c) = 0 := by
      rw [Finset.sum_sub_distrib]
      have he : (∑ c, total c) = ∑ i, ∑ c, M i c := by
        rw [show (∑ c, total c) = ∑ i, ∑ c, M i (p i + c) from Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Equiv.sum_comp (Equiv.addLeft (p i)) (M i))
      rw [he]
      simp [hrow, Finset.sum_const, hq0]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sub_nonneg.mpr (hbound c))).mp
      hsum 0 (mem_univ _)
    simpa [total] using sub_eq_zero.mp hz |>.symm
  have hdiff (i i' j j' : Fin q) : M i j - M i j' = M i' j - M i' j' := by
    by_cases hi : i = i'
    · rw [hi]
    by_cases hj : j = j'
    · rw [hj]
      simp
    let e := Equiv.swap i j
    have he : e i = j := Equiv.swap_apply_left i j
    have he' : e i' ≠ j := by
      intro h
      exact hi (e.injective (he.trans h.symm))
    let p : Equiv.Perm (Fin q) := e.trans (Equiv.swap (e i') j')
    have hp : p i = j := by
      change Equiv.swap (e i') j' (e i) = j
      rw [he, Equiv.swap_apply_of_ne_of_ne (Ne.symm he') hj]
    have hp' : p i' = j' := Equiv.swap_apply_left (e i') j'
    exact sum_eq_of_swap M p hi hp hp' hflat
  have hconstant (i j j' : Fin q) : M i j = M i j' := by
    have he : ((q : ℝ) * (M i j - M i j')) = ∑ i', (M i' j - M i' j') := by
      calc
        _ = ∑ _ : Fin q, (M i j - M i j') := by simp [mul_sub]
        _ = _ := Finset.sum_congr rfl (fun i' _ => hdiff i i' j j')
    rw [Finset.sum_sub_distrib, hcol, hcol, sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hq0)
  intro i j
  have he : (q : ℝ) * M i j = 1 / (q : ℝ) := calc
    _ = ∑ _ : Fin q, M i j := by simp
    _ = ∑ j', M i j' := Finset.sum_congr rfl (fun j' _ => hconstant i j j')
    _ = _ := hrow i
  apply (eq_div_iff (pow_ne_zero _ hq0)).mpr
  calc
    _ = (q : ℝ) * ((q : ℝ) * M i j) := by ring
    _ = 1 := by rw [he]; field_simp

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
