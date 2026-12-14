import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.Trigonometric
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Real multivariate polynomials evaluated on the circle of two vectors. -/

open Complex MeasureTheory Polynomial Real
open scoped BigOperators Topology Interval ComplexConjugate

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The actual polynomial restriction to a circular orbit. -/
def polynomialOrbit {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (x y : Fin d → ℝ) (θ : ℝ) : ℝ :=
  MvPolynomial.eval (fun i => x i*Real.cos θ+y i*Real.sin θ) f

private def orbitCoordinate (x y : ℝ) : ℂ[X] :=
  C (((x : ℂ)-I*(y : ℂ))/2)*X^2 + C (((x : ℂ)+I*(y : ℂ))/2)

private theorem orbitCoordinate_degree (x y : ℝ) : (orbitCoordinate x y).natDegree ≤ 2 := by
  unfold orbitCoordinate
  have h₁ : (C (((x : ℂ)-I*(y : ℂ))/2)*X^2).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
  exact (natDegree_add_le_of_le h₁ (show (C (((x : ℂ)+I*(y : ℂ))/2)).natDegree ≤ 0 by simp)).trans
    (by norm_num)

private theorem orbitCoordinate_eval (x y θ : ℝ) :
    (orbitCoordinate x y).eval (circleMap 0 1 θ) =
      circleMap 0 1 θ * ((x*Real.cos θ+y*Real.sin θ : ℝ) : ℂ) := by
  let z := circleMap 0 1 θ
  have hc : z.re = Real.cos θ := by simp [z, circleMap_zero_re]
  have hs : z.im = Real.sin θ := by simp [z, circleMap_zero_im]
  have hzn : ‖z‖ = 1 := by simp [z, norm_circleMap_zero]
  have hz : z*conj z = 1 := by rw [Complex.mul_conj', hzn]; norm_num
  have hv : z = (Real.cos θ : ℂ) + I*(Real.sin θ : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hc, hs, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hv' : conj z = (Real.cos θ : ℂ) - I*(Real.sin θ : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hc, hs, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : z * (Real.cos θ : ℂ) = (z^2+1)/2 := by
    rw [← hz]
    linear_combination -(z/2)*hv-(z/2)*hv'
  have hsin : z * (Real.sin θ : ℂ) = I*(1-z^2)/2 := by
    rw [← hz]
    have hI : I^2 = -1 := I_sq
    linear_combination (I*z/2)*(hv-hv') + (z*(Real.sin θ : ℂ))*hI
  unfold orbitCoordinate
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, ofReal_add, ofReal_mul]
  change _ = z * ((x : ℂ)*(Real.cos θ : ℂ)+(y : ℂ)*(Real.sin θ : ℂ))
  rw [mul_add, mul_left_comm z, mul_left_comm z, hcos, hsin]
  ring

/-- Multiplication by z^D clears all negative powers in the circle
restriction of a multivariate polynomial of degree at most D. -/
def orbitNumerator {d : ℕ} (f : MvPolynomial (Fin d) ℝ) (x y : Fin d → ℝ) (D : ℕ) : ℂ[X] :=
  ∑ s ∈ f.support, C (f.coeff s : ℂ) * X^(D - s.sum (fun _ e => e)) *
    s.prod (fun i e => orbitCoordinate (x i) (y i)^e)

theorem orbitNumerator_degree {d D : ℕ} (f : MvPolynomial (Fin d) ℝ)
    (x y : Fin d → ℝ) (hdeg : f.totalDegree ≤ D) : (orbitNumerator f x y D).natDegree ≤ 2*D := by
  unfold orbitNumerator
  apply natDegree_sum_le_of_forall_le
  intro s hs
  have hds := (MvPolynomial.le_totalDegree hs).trans hdeg
  have hprod : (s.prod (fun i e => orbitCoordinate (x i) (y i)^e)).natDegree ≤
      2*(s.sum (fun _ e => e)) := by
    unfold Finsupp.prod Finsupp.sum
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm 2]
    exact natDegree_pow_le_of_le _ (orbitCoordinate_degree _ _)
  have h₁ : (C (f.coeff s : ℂ) * X^(D - s.sum (fun _ e => e))).natDegree ≤ D - s.sum (fun _ e => e) :=
    natDegree_mul_le.trans (by simp)
  exact natDegree_mul_le.trans (by omega)

theorem orbitNumerator_eval {d D : ℕ} (f : MvPolynomial (Fin d) ℝ)
    (x y : Fin d → ℝ) (hdeg : f.totalDegree ≤ D) (θ : ℝ) :
    (orbitNumerator f x y D).eval (circleMap 0 1 θ) =
      circleMap 0 1 θ^D * (polynomialOrbit f x y θ : ℂ) := by
  let z := circleMap 0 1 θ
  unfold orbitNumerator polynomialOrbit
  rw [MvPolynomial.eval_eq]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X,
    Finsupp.prod, eval_prod, orbitCoordinate_eval, ofReal_sum, ofReal_mul, ofReal_prod, ofReal_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hds := (MvPolynomial.le_totalDegree hs).trans hdeg
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  change (f.coeff s : ℂ)*z^(D-s.sum (fun _ e => e)) *
    (z^(s.sum (fun _ e => e))*(∏ i ∈ s.support, ((x i*Real.cos θ+y i*Real.sin θ : ℝ) : ℂ)^(s i))) =
    z^D * ((f.coeff s : ℂ)*(∏ i ∈ s.support, ((x i*Real.cos θ+y i*Real.sin θ : ℝ) : ℂ)^(s i)))
  rw [← mul_assoc, ← mul_assoc, mul_assoc (f.coeff s : ℂ), ← pow_add, Nat.sub_add_cancel hds]
  ring

/-- The exact angular tail for an actual degree-D multivariate polynomial
evaluated along any circular orbit, including identically zero orbits. -/
theorem polynomialOrbit_tail {d D : ℕ} (f : MvPolynomial (Fin d) ℝ)
    (x y : Fin d → ℝ) (hD : 1 ≤ D) (hdeg : f.totalDegree ≤ D) {u : ℝ} (hu : 0 < u) :
    (∫ θ in (0 : ℝ)..2*π,
      {θ : ℝ | |deriv (polynomialOrbit f x y) θ| > u*|polynomialOrbit f x y θ|}.indicator 1 θ) /
        (2*π) ≤ 2*(D : ℝ)/(u+D) := by
  by_cases hn : ∃ θ, polynomialOrbit f x y θ ≠ 0
  · obtain ⟨θ,hθ⟩ := hn
    have hP : orbitNumerator f x y D ≠ 0 := by
      intro h0
      have hh := orbitNumerator_eval f x y hdeg θ
      have hunit : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
      have hz : circleMap 0 1 θ ≠ 0 := norm_pos_iff.mp (by rw [hunit]; norm_num)
      rw [h0, eval_zero] at hh
      exact (mul_ne_zero (pow_ne_zero _ hz) (by exact_mod_cast hθ)) hh.symm
    have hd : Differentiable ℝ (polynomialOrbit f x y) := by
      unfold polynomialOrbit
      simp_rw [MvPolynomial.eval_eq]
      fun_prop
    exact trigonometric_boundary_tail hd (orbitNumerator f x y D) hP hD
      (orbitNumerator_degree f x y hdeg) (orbitNumerator_eval f x y hdeg) hu
  · push_neg at hn
    rw [show polynomialOrbit f x y = fun _ => 0 from funext hn]
    simp
    positivity

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
