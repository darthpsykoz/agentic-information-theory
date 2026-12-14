import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.Trigonometry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The secant kernel on the negative-cosine region and the exact zero-parameter boundary. -/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set

noncomputable def secantSlope (a : ℝ) : ℝ := 2 * (exp (-a/2) - exp (-a))

noncomputable def secantResidual (a s : ℝ) : ℝ := exp (a*s) - exp (-a) - secantSlope a * (1 + s)

noncomputable def secantConstant : ℝ := 1/3 + 3/π^2 - sqrt 3/π

noncomputable def secantCoefficient (a : ℝ) : ℝ :=
  3 * (∫ w in (0 : ℝ)..(2/3), w * exponentialKernel a w) +
    (1/3 - 2*secantConstant) * exp (-a) + 2 * secantConstant * exp (-a/2)

theorem secant_residual_nonpos (a s : ℝ) (hs₀ : -1 ≤ s) (hs₁ : s ≤ -1/2) :
    secantResidual a s ≤ 0 := by
  let v := 2 * (1+s)
  have hv₀ : 0 ≤ v := by dsimp [v]; linarith
  have hv₁ : 0 ≤ 1-v := by dsimp [v]; linarith
  have h := convexOn_exp.2 (mem_univ (-a)) (mem_univ (-a/2)) hv₁ hv₀ (by ring)
  simp only [smul_eq_mul] at h
  have he : (1-v)*(-a) + v*(-a/2) = a*s := by dsimp [v]; ring
  rw [he] at h
  unfold secantResidual secantSlope
  dsimp [v] at h
  linarith only [h]

@[simp] theorem secantResidual_at_left (a : ℝ) : secantResidual a (-1) = 0 := by
  unfold secantResidual
  simp

@[simp] theorem secantResidual_at_right (a : ℝ) : secantResidual a (-1/2) = 0 := by
  unfold secantResidual secantSlope
  rw [show a * (-1/2) = -a/2 by ring]
  ring

private theorem secantResidual_hasDerivAt (a s : ℝ) :
    HasDerivAt (secantResidual a) (a * exp (a*s) - secantSlope a) s := by
  have h := (((hasDerivAt_id s).const_mul a).exp.sub_const (exp (-a))).sub
    (((hasDerivAt_id s).const_add 1).const_mul (secantSlope a))
  convert h using 1
  · ext t
    unfold secantResidual
    simp only [Pi.sub_apply, id_eq]
  · simp [mul_comm]

theorem secant_residual_positive_derivative {a s : ℝ} (ha : 0 < a) (hs : -1/2 ≤ s) :
    0 < deriv (secantResidual a) s := by
  rw [(secantResidual_hasDerivAt a s).deriv]
  have hl := add_one_lt_exp (show -a/2 ≠ 0 by linarith)
  have hx : 0 < a - 2 + 2 * exp (-a/2) := by linarith only [hl]
  have hp := mul_pos (exp_pos (-a/2)) hx
  have hb := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs ha.le)) ha.le
  rw [show a * (-1/2) = (-a)/2 by ring] at hb
  have hprod : exp (-a/2) * exp (-a/2) = exp (-a) := by
    rw [← exp_add, show -a/2 + -a/2 = -a by ring]
  unfold secantSlope
  nlinarith only [hp, hb, hprod]

theorem secant_residual_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (secantResidual a) (Ici (-1/2)) := by
  have hc : Continuous (secantResidual a) :=
    continuous_iff_continuousAt.mpr fun s => (secantResidual_hasDerivAt a s).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun s hs => ?_
  rw [interior_Ici] at hs
  exact secant_residual_positive_derivative ha hs.le

theorem exponential_difference_ge {a : ℝ} (ha : 0 ≤ a) (v : Fin 3 → ℝ)
    (hv : ∀ i, |v i| ≤ 1/2) :
    differenceCoefficient (exponentialKernel a) * normSq v ≤
      differenceFunctional (exponentialKernel a) v := by
  apply differenceFunctional_ge _ v hv
  intro x hx y hy hxy
  unfold exponentialKernel cosineKernel
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (antitoneOn_cos ⟨mul_nonneg pi_pos.le hx.1, by nlinarith [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]⟩
      ⟨mul_nonneg pi_pos.le hy.1, by nlinarith [mul_le_mul_of_nonneg_left hy.2 pi_pos.le]⟩
      (mul_le_mul_of_nonneg_left hxy pi_pos.le)) ha)

/-- The zero-parameter boundary of Theorem 1, with the original constants and arc integrals. -/
theorem secant_at_zero (p q : Fin 3 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 3))
    (hq : q ∈ stdSimplex ℝ (Fin 3)) :
    arcExcess (exponentialKernel 0) p q =
      secantCoefficient 0 * normSq (centered (midpoint p q)) -
        differenceCoefficient (exponentialKernel 0) * normSq (halfDifference p q) := by
  have hker : exponentialKernel 0 = fun _ => 1 := by ext x; simp [exponentialKernel]
  have hA : secantCoefficient 0 = 1 := by
    unfold secantCoefficient
    simp only [hker, mul_one, integral_id, neg_zero, zero_div, exp_zero]
    ring
  have hB : differenceCoefficient (exponentialKernel 0) = 1 := by
    unfold differenceCoefficient
    rw [hker]
    simp only [mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun w : ℝ => w)
      (continuous_const.intervalIntegrable (0 : ℝ) 1) (continuous_id.intervalIntegrable (0 : ℝ) 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hL (x y : ℝ) : arcIntegral (exponentialKernel 0) x y = x*y := by
    simp only [hker, arcIntegral, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hP := hp.2
  have hQ := hq.2
  simp only [Fin.sum_univ_three] at hP hQ
  simp only [arcExcess, hL, hA, hB, one_mul, normSq, centered, midpoint, halfDifference, Fin.sum_univ_three]
  linear_combination (hP + hQ) / 3

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
