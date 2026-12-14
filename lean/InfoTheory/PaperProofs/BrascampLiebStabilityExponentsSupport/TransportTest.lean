import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PointwiseConverse
import Mathlib.Algebra.Order.Group.MinMax

/-! The two-coordinate transport test used in the commuting obstruction. -/

open MeasureTheory Filter Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

open RdpFisherWassersteinLaw (squaredError squaredWassersteinCost rootWassersteinCost)

/-- The transport test detects simultaneous magnitude in both coordinates. -/
noncomputable def minAbsTest (x : Fin 2 → ℝ) : ℝ := min |x 0| |x 1|

theorem abs_minAbsTest_sub_le (x y : Fin 2 → ℝ) :
    |minAbsTest x - minAbsTest y| ≤ Real.sqrt (squaredError x y) := by
  have hcoord (i : Fin 2) : |x i - y i| ≤ Real.sqrt (squaredError x y) := by
    have hsq : (x i - y i) ^ 2 ≤ squaredError x y := by
      unfold squaredError
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_abs_sub_abs_le_abs_sub _ _).trans (hcoord 0))
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (hcoord 1))

private theorem measurable_minAbsTest : Measurable minAbsTest := by
  unfold minAbsTest
  fun_prop

private theorem eLpNorm_sqrt_squaredError (γ : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    eLpNorm (fun p => Real.sqrt (squaredError p.1 p.2)) 2 γ =
      (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂γ) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Real.sqrt (squaredError p.1 p.2)) := by
    unfold squaredError
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro p
  have hsq : 0 ≤ squaredError p.1 p.2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq]

/-- The difference of the two test norms is bounded by the rooted quadratic
coupling cost. Written additively, the bound also applies to infinite norms.
It is obtained by testing every coupling and taking the infimum. -/
theorem minAbsTest_l2_le_add_rootWasserstein (ν μ : Measure (Fin 2 → ℝ)) :
    eLpNorm minAbsTest 2 ν ≤ eLpNorm minAbsTest 2 μ + rootWassersteinCost ν μ := by
  rw [rootWassersteinCost, squaredWassersteinCost, ENNReal.iInf_rpow_of_pos (by norm_num),
    ENNReal.add_iInf]
  apply le_iInf
  intro p
  let f (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := minAbsTest z.1
  let g (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := minAbsTest z.2
  have hf : Measurable f := measurable_minAbsTest.comp measurable_fst
  have hg : Measurable g := measurable_minAbsTest.comp measurable_snd
  have hν : eLpNorm minAbsTest 2 ν = eLpNorm f 2 p.val := calc
    _ = eLpNorm minAbsTest 2 (p.val.map Prod.fst) :=
      congrArg (fun m : Measure (Fin 2 → ℝ) => eLpNorm minAbsTest 2 m) p.property.2.1.symm
    _ = _ := eLpNorm_map_measure measurable_minAbsTest.aestronglyMeasurable measurable_fst.aemeasurable
  have hμ : eLpNorm minAbsTest 2 μ = eLpNorm g 2 p.val := calc
    _ = eLpNorm minAbsTest 2 (p.val.map Prod.snd) :=
      congrArg (fun m : Measure (Fin 2 → ℝ) => eLpNorm minAbsTest 2 m) p.property.2.2.symm
    _ = _ := eLpNorm_map_measure measurable_minAbsTest.aestronglyMeasurable measurable_snd.aemeasurable
  rw [hν, hμ, ← eLpNorm_sqrt_squaredError]
  have htri : eLpNorm f 2 p.val ≤ eLpNorm g 2 p.val + eLpNorm (f - g) 2 p.val := by
    calc
      _ = eLpNorm (g + (f - g)) 2 p.val := by
        congr 1
        abel
      _ ≤ _ := eLpNorm_add_le (by norm_num)
  have htest : eLpNorm (f - g) 2 p.val ≤
      eLpNorm (fun z => Real.sqrt (squaredError z.1 z.2)) 2 p.val := by
    apply eLpNorm_mono_real (hf.sub hg).aestronglyMeasurable
    intro z
    simpa only [Real.norm_eq_abs, Pi.sub_apply, f, g] using abs_minAbsTest_sub_le z.1 z.2
  exact htri.trans (add_le_add (le_refl _) htest)

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
