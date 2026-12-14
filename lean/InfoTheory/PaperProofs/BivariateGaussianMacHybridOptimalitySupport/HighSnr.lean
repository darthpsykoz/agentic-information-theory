import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The benchmark and the high-SNR expansion of the exact scalar value. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

noncomputable def leadingCoefficient (ρ : ℝ) : ℝ := Real.sqrt ((1-ρ)/2)
noncomputable def secondCoefficient (ρ : ℝ) : ℝ := ρ*(1-ρ)/(4*(1+ρ))

/-- Exact evaluation of the algebraic value in Corollary 2(1). -/
theorem benchmark_value : Φ (1/2) 5 = 1/Real.sqrt 22 + 1/132 := by
  unfold Φ
  norm_num

/-- An explicit error bound for the high-SNR expression in Corollary 2(2). -/
theorem highSNR_error_bound {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 1 ≤ p) :
    |Φ ρ p - (leadingCoefficient ρ / Real.sqrt p + secondCoefficient ρ / p)| ≤
       (leadingCoefficient ρ/4+secondCoefficient ρ/2)/(p*Real.sqrt p) := by
  let A := leadingCoefficient ρ
  let B := secondCoefficient ρ
  let x := 1/(2*p)
  let s := Real.sqrt (1+x)
  have hp₀ : 0 < p := by linarith
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := div_nonneg (mul_nonneg h₀.le (sub_nonneg.mpr h₁.le)) (by positivity)
  have hR : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp₀
  have hx : 0 < x := by dsimp [x]; positivity
  have h₁x : 0 < 1+x := by positivity
  have hs₁ : 1 ≤ s := by
    have ht := Real.sqrt_le_sqrt (show 1 ≤ 1+x by linarith)
    simpa [s] using ht
  have hs : 0 < s := by linarith
  have hss : s^2 = 1+x := Real.sq_sqrt h₁x.le
  have hroot : Real.sqrt ((1-ρ)/(1+2*p)) = (A/Real.sqrt p)/s := by
    have he : (1-ρ)/(1+2*p) = ((1-ρ)/2)/(p*(1+x)) := by
      dsimp [x]
      field_simp [hp₀.ne', show 1+2*p ≠ 0 by positivity]
      ring
    rw [he, Real.sqrt_div (by linarith : 0 ≤ (1-ρ)/2), Real.sqrt_mul hp₀.le]
    unfold A leadingCoefficient s
    ring
  have hrat : ρ*(1-ρ)/(2*(1+ρ)*(1+2*p)) = (B/p)/(1+x) := by
    dsimp [B, x, secondCoefficient]
    field_simp [hp₀.ne', show 1+ρ ≠ 0 by positivity, show 1+2*p ≠ 0 by positivity]
    ring
  have hformula : Φ ρ p = (A/Real.sqrt p)/s + (B/p)/(1+x) := by rw [Φ, hroot, hrat]
  have ha : 0 ≤ A/Real.sqrt p := div_nonneg hA hR.le
  have hb : 0 ≤ B/p := div_nonneg hB hp₀.le
  have hslope : 0 ≤ 1-1/s ∧ 1-1/s ≤ x/2 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith))
    · have he : 1-1/s = x/(s*(s+1)) := by
        field_simp [hs.ne', show s+1 ≠ 0 by positivity]
        nlinarith only [hss]
      rw [he]
      apply div_le_div_of_nonneg_left hx.le (by norm_num)
      nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁), hs₁]
  have hratlope : 0 ≤ 1-1/(1+x) ∧ 1-1/(1+x) ≤ x := by
    have he : 1-1/(1+x) = x/(1+x) := by field_simp [h₁x.ne']; ring
    rw [he]
    exact ⟨div_nonneg hx.le h₁x.le, div_le_self hx.le (by linarith)⟩
  have hm₁ := mul_le_mul_of_nonneg_left hslope.2 ha
  have hm₂ := mul_le_mul_of_nonneg_left hratlope.2 hb
  have he : Φ ρ p - (A/Real.sqrt p+B/p) =
      -((A/Real.sqrt p)*(1-1/s)+(B/p)*(1-1/(1+x))) := by rw [hformula]; ring
  have hnon : 0 ≤ (A/Real.sqrt p)*(1-1/s)+(B/p)*(1-1/(1+x)) :=
    add_nonneg (mul_nonneg ha hslope.1) (mul_nonneg hb hratlope.1)
  change |Φ ρ p - (A/Real.sqrt p+B/p)| ≤ (A/4+B/2)/(p*Real.sqrt p)
  rw [he, abs_neg, abs_of_nonneg hnon]
  calc
    _ ≤ (A/Real.sqrt p)*(x/2)+(B/p)*x := add_le_add hm₁ hm₂
    _ = (A/4)/(p*Real.sqrt p)+(B/2)/(p*p) := by
      dsimp [x]
      field_simp [hp₀.ne', hR.ne']
      ring
    _ ≤ (A/4)/(p*Real.sqrt p)+(B/2)/(p*Real.sqrt p) := by
      gcongr
      have hsp : Real.sqrt p ≤ p :=
        (Real.sqrt_le_iff).mpr ⟨hp₀.le, by nlinarith only [mul_nonneg hp₀.le (sub_nonneg.mpr hp)]⟩
      exact hsp
    _ = _ := (add_div _ _ _).symm

/-- The remainder of the normalized high-SNR formula is `O(p⁻³ᐟ²)`. -/
theorem highSNR_expansion {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    (fun p : ℝ => Φ ρ p - (leadingCoefficient ρ / Real.sqrt p + secondCoefficient ρ / p))
      =O[atTop] (fun p : ℝ => p ^ (-(3/2) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (leadingCoefficient ρ/4 + secondCoefficient ρ/2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp₀ : 0 < p := by linarith
  have he : p ^ (-(3/2) : ℝ) = (p*Real.sqrt p)⁻¹ := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_neg hp₀.le, Real.rpow_add hp₀,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hnon : 0 ≤ (p*Real.sqrt p)⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, he, abs_of_nonneg hnon]
  simpa only [div_eq_mul_inv] using highSNR_error_bound h₀ h₁ hp

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
