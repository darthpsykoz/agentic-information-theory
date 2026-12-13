import InfoTheory.Problems.MmseDimensionSingleCrossing
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Equality in law for the Gaussian noise in the stacked canonical statistic. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace InfoTheory.Solutions.MmseDimensionSingleCrossingSupport

open InfoTheory.Problems.MmseDimensionSingleCrossing

private theorem charFun_stdGaussian_linear {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) :
    charFun ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) t =
      Complex.exp (- (‖L.adjoint t‖ : ℂ) ^ 2 / 2) := by
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (L.adjoint t) := by
      rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
      simp only [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := charFun_stdGaussian _

private theorem gramMat_eq_transpose_mul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    gramMat H = H.transpose * H := by
  ext i j
  rfl

private theorem transpose_clm_adjoint {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) H.transpose).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) H := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  ext i j
  simp [Matrix.star_eq_conjTranspose]

private theorem gram_quadratic_eq_norm_sq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ⟪t, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMat H) t⟫ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H t‖ ^ 2 := by
  rw [gramMat_eq_transpose_mul, map_mul]
  change ⟪t, Matrix.toEuclideanCLM (𝕜 := ℝ) H.transpose
    (Matrix.toEuclideanCLM (𝕜 := ℝ) H t)⟫ = _
  rw [← real_inner_comm t, ← ContinuousLinearMap.adjoint_inner_right,
    transpose_clm_adjoint, real_inner_self_eq_norm_sq]

/-- If the Gram matrices add, then the sum of the independent transposed noises has
exactly the same law as the transposed noise for the combined channel. The channels
may be singular. -/
theorem map_stdGaussian_transpose_add {d : ℕ} (H B K : Matrix (Fin d) (Fin d) ℝ)
    (h : gramMat H + gramMat B = gramMat K) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let L (A : Matrix (Fin d) (Fin d) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A.transpose
    (γ.prod γ).map (fun z => L H z.1 + L B z.2) = γ.map (L K) := by
  dsimp only
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let L (A : Matrix (Fin d) (Fin d) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A.transpose
  change (γ.prod γ).map (fun z => L H z.1 + L B z.2) = γ.map (L K)
  have mL (A : Matrix (Fin d) (Fin d) ℝ) : Measurable (L A) := (L A).continuous.measurable
  rw [show (γ.prod γ).map (fun z => L H z.1 + L B z.2) =
      ((γ.map (L H)).prod (γ.map (L B))).map (fun z => z.1 + z.2) by
    rw [Measure.map_prod_map _ _ (mL H) (mL B), Measure.map_map (by fun_prop)
      ((mL H).prodMap (mL B))]
    rfl]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply]
  simp only [γ, L, charFun_stdGaussian_linear, transpose_clm_adjoint, ← Complex.exp_add]
  have hv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K t‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H t‖ ^ 2 +
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B t‖ ^ 2 := by
    simp only [← gram_quadratic_eq_norm_sq, ← h, map_add, add_apply, inner_add_right]
  apply congrArg Complex.exp
  have hv' := congrArg (fun a : ℝ => (a : ℂ)) hv
  push_cast at hv'
  rw [hv']
  ring

run_cmd do
  let decl := ``map_stdGaussian_transpose_add
  let extra := (← Lean.collectAxioms decl).filter
    (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless extra.isEmpty do
    throwError "{decl} depends on unexpected axioms {extra}"

end InfoTheory.Solutions.MmseDimensionSingleCrossingSupport
