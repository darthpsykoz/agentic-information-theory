import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.Angular

/-! Necessary coefficients of a quadratic bound on the normalized three-cell simplex. -/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open MeasureTheory Set

noncomputable def cosineKernel (w : ℝ) : ℝ := Real.cos (Real.pi * w)

noncomputable def exponentialKernel (a w : ℝ) : ℝ := Real.exp (a * cosineKernel w)

private theorem exponentialKernel_continuous (a : ℝ) : Continuous (exponentialKernel a) := by
  unfold exponentialKernel cosineKernel
  fun_prop

private theorem exponentialKernel_even (a : ℝ) : Function.Even (exponentialKernel a) := by
  intro w
  simp only [exponentialKernel, cosineKernel, mul_neg, Real.cos_neg]

/-- The boundary-point coefficient in Theorem 4. -/
noncomputable def halfCoefficient (a : ℝ) : ℝ :=
  3 * (∫ w in (0 : ℝ)..(2/3), w * exponentialKernel a w) +
    6 * ∫ w in (2/3 : ℝ)..1, (1 - w) * exponentialKernel a w

def IsQuadraticArcBound (a A B : ℝ) : Prop :=
  ∀ p q : Fin 3 → ℝ, p ∈ stdSimplex ℝ (Fin 3) → q ∈ stdSimplex ℝ (Fin 3) →
    arcExcess (exponentialKernel a) p q ≤
      A * normSq (centered (midpoint p q)) - B * normSq (halfDifference p q)

private theorem halfCoefficient_eq_triangle (a : ℝ) :
    halfCoefficient a = 6 * triangleIntegral (exponentialKernel a) 1 -
      9 * triangleIntegral (exponentialKernel a) (2/3) := by
  let r := exponentialKernel a
  have h₁ : Continuous (fun w => (1 - w) * r w) :=
    (continuous_const.sub continuous_id).mul (exponentialKernel_continuous a)
  have h₂ : Continuous (fun w => ((2/3 : ℝ) - w) * r w) :=
    (continuous_const.sub continuous_id).mul (exponentialKernel_continuous a)
  have he (w : ℝ) : (2 * ((1 - w) * r w) - 3 * (((2/3 : ℝ) - w) * r w)) = w * r w := by
    ring
  unfold halfCoefficient triangleIntegral
  change 3 * (∫ w in (0 : ℝ)..(2/3), w * r w) +
    6 * (∫ w in (2/3 : ℝ)..1, (1 - w) * r w) = _
  simp_rw [← he]
  rw [intervalIntegral.integral_sub ((h₁.const_mul 2).intervalIntegrable 0 (2/3))
    ((h₂.const_mul 3).intervalIntegrable 0 (2/3))]
  simp_rw [intervalIntegral.integral_const_mul]
  change _ = 6 * (∫ w in (0 : ℝ)..1, (1 - w) * r w) - _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.intervalIntegrable 0 (2/3))
    (h₁.intervalIntegrable (2/3) 1)]
  ring

/-- Theorem 4(a): two actual points of the three-cell simplex force both inequalities. -/
theorem pareto_necessary {a A B : ℝ} (h : IsQuadraticArcBound a A B) :
    halfCoefficient a ≤ A ∧
      B - differenceCoefficient (exponentialKernel a) ≤ (A - halfCoefficient a) / 3 := by
  let r := exponentialKernel a
  let m : Fin 3 → ℝ := ![1/2, 1/2, 0]
  let p : Fin 3 → ℝ := ![1, 0, 0]
  let q : Fin 3 → ℝ := ![0, 1, 0]
  have hm : m ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i; fin_cases i <;> norm_num [m]
    · norm_num [m, Fin.sum_univ_three]
  have hp : p ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i; fin_cases i <;> norm_num [p]
    · norm_num [p, Fin.sum_univ_three]
  have hq : q ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i; fin_cases i <;> norm_num [q]
    · norm_num [q, Fin.sum_univ_three]
  have hG : meanFunctional r m = halfCoefficient a / 6 := by
    rw [halfCoefficient_eq_triangle]
    norm_num [meanFunctional, m, r, Fin.sum_univ_three]
    ring
  have hm₀ : midpoint m m = m := by ext i; simp only [midpoint]; ring
  have hm₁ : midpoint p q = m := by ext i; fin_cases i <;> norm_num [midpoint,p,q,m]
  have hn : normSq (centered m) = 1/6 := by
    norm_num [normSq, centered, m, Fin.sum_univ_three]
  have hd₀ : normSq (halfDifference m m) = 0 := by simp [normSq, halfDifference]
  have hd₁ : normSq (halfDifference p q) = 1/2 := by
    norm_num [normSq, halfDifference, p, q, Fin.sum_univ_three]
  have hH₀ : differenceFunctional r (halfDifference m m) = 0 := by
    simp [differenceFunctional, halfDifference]
  have hH₁ : differenceFunctional r (halfDifference p q) = differenceCoefficient r / 2 := by
    norm_num [differenceFunctional, differenceCoefficient, triangleIntegral, halfDifference,
      p, q, Fin.sum_univ_three]
    ring
  have h₁ := h m m hm hm
  have h₂ := h p q hp hq
  change arcExcess r m m ≤ _ at h₁
  change arcExcess r p q ≤ _ at h₂
  rw [arcExcess_decouple (fun x y => (exponentialKernel_continuous a).intervalIntegrable x y)
    (exponentialKernel_even a),
    hm₀, hG, hH₀, hn, hd₀] at h₁
  rw [arcExcess_decouple (fun x y => (exponentialKernel_continuous a).intervalIntegrable x y)
    (exponentialKernel_even a),
    hm₁, hG, hH₁, hn, hd₁] at h₂
  constructor
  · linarith
  · change B - differenceCoefficient r ≤ _
    linarith

/-- The diagonal penalty bounds and equality case of Theorem 4(b). -/
theorem pareto_diagonal_penalty {a A B : ℝ} (h : IsQuadraticArcBound a A B) :
    (B - A) / 4 ≤ (differenceCoefficient (exponentialKernel a) - halfCoefficient a) / 4 -
      (A - halfCoefficient a) / 6 ∧
    (differenceCoefficient (exponentialKernel a) - halfCoefficient a) / 4 -
      (A - halfCoefficient a) / 6 ≤ (differenceCoefficient (exponentialKernel a) - halfCoefficient a) / 4 ∧
    ((B - A) / 4 = (differenceCoefficient (exponentialKernel a) - halfCoefficient a) / 4 →
      A = halfCoefficient a ∧ B = differenceCoefficient (exponentialKernel a)) := by
  obtain ⟨hA,hB⟩ := pareto_necessary h
  refine ⟨by linarith, by linarith, fun he => ⟨?_, ?_⟩⟩ <;> linarith

/-- The cross coefficient along the frontier of Theorem 4(b). -/
theorem pareto_frontier_cross {a A B : ℝ} (h : IsQuadraticArcBound a A B)
    (hfront : B = differenceCoefficient (exponentialKernel a) + (A - halfCoefficient a) / 3) :
    (A + B) / 2 = (halfCoefficient a + differenceCoefficient (exponentialKernel a)) / 2 +
      (2 / 3) * (A - halfCoefficient a) ∧
    (halfCoefficient a + differenceCoefficient (exponentialKernel a)) / 2 ≤ (A+B)/2 := by
  have hA := (pareto_necessary h).1
  constructor <;> linarith

/-- Pointwise comparison with a frontier coefficient at fixed `A`. -/
theorem pareto_frontier_pointwise {a A B : ℝ} (h : IsQuadraticArcBound a A B)
    (p q : Fin 3 → ℝ) :
    A * normSq (centered (midpoint p q)) -
        (differenceCoefficient (exponentialKernel a) + (A - halfCoefficient a) / 3) *
          normSq (halfDifference p q) ≤
      A * normSq (centered (midpoint p q)) - B * normSq (halfDifference p q) := by
  have hB : B ≤ differenceCoefficient (exponentialKernel a) + (A - halfCoefficient a) / 3 :=
    by linarith only [(pareto_necessary h).2]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hB (Finset.sum_nonneg fun i _ => sq_nonneg _)) _

/-- Moving along the frontier to larger `A` increases the cross coefficient and lowers the diagonal penalty. -/
theorem pareto_frontier_strict {a A B : ℝ} (h : IsQuadraticArcBound a A B)
    (hfront : B = differenceCoefficient (exponentialKernel a) + (A - halfCoefficient a) / 3)
    (hA : halfCoefficient a < A) :
    (halfCoefficient a + differenceCoefficient (exponentialKernel a)) / 2 < (A + B) / 2 ∧
    (B - A) / 4 < (differenceCoefficient (exponentialKernel a) - halfCoefficient a) / 4 := by
  have hcross := (pareto_frontier_cross h hfront).1
  have hdiag := (pareto_diagonal_penalty h).1
  constructor <;> linarith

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
