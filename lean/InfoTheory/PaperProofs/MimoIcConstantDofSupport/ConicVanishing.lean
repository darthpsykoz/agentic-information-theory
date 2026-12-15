module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Extracting homogeneous equations along scalar lines in Lemma 1. -/

public section

open MvPolynomial

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- If a polynomial vanishes on the entire line through a fiber point, each
homogeneous component in the fiber variables vanishes at that point. -/
theorem homogeneous_eval_vanish {ι σ : Type} [Fintype ι] [Fintype σ]
    (p : MvPolynomial σ (MvPolynomial ι ℂ)) (x : ι → ℂ) (y : σ → ℂ)
    (h : ∀ c : ℂ, eval (c • y) (MvPolynomial.map (eval x) p) = 0) (n : ℕ) :
    eval y (MvPolynomial.map (eval x) (homogeneousComponent n p)) = 0 := by
  let a (k : ℕ) := eval y (MvPolynomial.map (eval x) (homogeneousComponent k p))
  let q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (p.totalDegree + 1), Polynomial.C (a k) * Polynomial.X ^ k
  have hq : q = 0 := by
    have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    apply Polynomial.funext
    intro c
    rw [Polynomial.eval_zero, ← h c]
    unfold q
    rw [Polynomial.eval_finsetSum]
    calc
      _ = ∑ k ∈ Finset.range (p.totalDegree + 1),
          eval (c • y) (MvPolynomial.map (eval x) (homogeneousComponent k p)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [((homogeneousComponent_isHomogeneous k p).map (eval x)).eval_smul,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact mul_comm _ _
      _ = _ := by rw [← map_sum, ← map_sum, sum_homogeneousComponent]
  by_cases hn : n ≤ p.totalDegree
  · have hc := congrArg (fun r : Polynomial ℂ => r.coeff n) hq
    simpa [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Nat.lt_succ_of_le hn, a] using hc
  · rw [homogeneousComponent_eq_zero n p (lt_of_not_ge hn), map_zero, map_zero]

run_cmd do
  let axioms ← Lean.collectAxioms ``homogeneous_eval_vanish
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "homogeneous_eval_vanish depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
