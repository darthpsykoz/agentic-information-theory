import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! The Poisson expectation of an ordinary Laguerre polynomial. -/

open scoped BigOperators NNReal Nat
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The ordinary Laguerre polynomial, with the normalization in Lemma 4. -/
noncomputable def ordinaryLaguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((-u) ^ j / (j ! : ℝ))

private noncomputable def besselSeriesTerm (v : ℝ) (j : ℕ) : ℝ :=
  (-v) ^ j / (j ! : ℝ)^2

private theorem summable_norm_besselSeriesTerm (v : ℝ) :
    Summable (fun j => ‖besselSeriesTerm v j‖) := by
  refine (Real.summable_pow_div_factorial |v|).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  simp only [besselSeriesTerm, norm_div, norm_pow, Real.norm_eq_abs, abs_neg, Nat.abs_cast]
  have hj : 1 ≤ (j ! : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  apply div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity)
  nlinarith

private theorem poissonLaguerre_eq_antidiagonal (r : ℝ≥0) (u : ℝ) (k : ℕ) :
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * ordinaryLaguerre k u =
      ∑ p ∈ Finset.antidiagonal k,
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ p.2 / (p.2 ! : ℝ)) *
          besselSeriesTerm ((r : ℝ) * u) p.1 := by
  unfold ordinaryLaguerre
  rw [Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc : (k.choose j : ℝ) * (j ! : ℝ) * ((k-j)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hbin : (k.choose j : ℝ) / (k ! : ℝ) = 1 / ((j ! : ℝ) * ((k-j)! : ℝ)) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    simpa only [mul_one, one_mul, ← mul_assoc] using hc
  have hpow : (r : ℝ)^k = (r : ℝ)^j * (r : ℝ)^(k-j) := by
    rw [← pow_add, show j + (k-j) = k by omega]
  rw [besselSeriesTerm, show -((r : ℝ) * u) = (r : ℝ) * -u by ring, mul_pow, hpow]
  calc
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)^j * (r : ℝ)^(k-j) * (-u)^j / (j ! : ℝ)) *
        ((k.choose j : ℝ) / (k ! : ℝ)) := by ring
    _ = _ := by rw [hbin]; ring

private theorem summable_norm_poissonMass (r : ℝ≥0) :
    Summable (fun k : ℕ => ‖Real.exp (-(r : ℝ)) * (r : ℝ)^k / (k ! : ℝ)‖) := by
  have h (k : ℕ) : ‖Real.exp (-(r : ℝ)) * (r : ℝ)^k / (k ! : ℝ)‖ =
      Real.exp (-(r : ℝ)) * (r : ℝ)^k / (k ! : ℝ) := Real.norm_of_nonneg (by positivity)
  simpa only [h] using (hasSum_one_poissonMeasure r).summable

/-- Absolute Poisson integrability for every real polynomial argument. -/
theorem ordinaryLaguerre_integrable_poisson (r : ℝ≥0) (u : ℝ) :
    Integrable (fun k => ordinaryLaguerre k u) (poissonMeasure r) := by
  let a (k : ℕ) := Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)
  have hb := summable_norm_besselSeriesTerm ((r : ℝ) * u)
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hb (summable_norm_poissonMass r)
  rw [integrable_poissonMeasure_iff]
  convert h using 1
  funext k
  change a k * ‖ordinaryLaguerre k u‖ = _
  rw [← Real.norm_of_nonneg (show 0 ≤ a k by dsimp [a]; positivity), ← norm_mul]
  rw [show a k * ordinaryLaguerre k u = _ from poissonLaguerre_eq_antidiagonal r u k]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- Absolute Cauchy multiplication evaluates the Laguerre expectation at the
Bessel power series. The factors are the Bessel series and a Poisson mass series. -/
theorem ordinaryLaguerre_poisson_eq_series (r : ℝ≥0) (u : ℝ) :
    (∫ k, ordinaryLaguerre k u ∂poissonMeasure r) =
      ∑' j, (-((r : ℝ) * u)) ^ j / (j ! : ℝ)^2 := by
  let a (k : ℕ) := Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_besselSeriesTerm ((r : ℝ) * u)) (summable_norm_poissonMass r)
  rw [integral_poissonMeasure' (ordinaryLaguerre_integrable_poisson r u)]
  calc
    _ = ∑' k, ∑ p ∈ Finset.antidiagonal k, besselSeriesTerm ((r : ℝ) * u) p.1 * a p.2 := by
      refine tsum_congr fun k => ?_
      rw [smul_eq_mul, poissonLaguerre_eq_antidiagonal]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ = (∑' j, besselSeriesTerm ((r : ℝ) * u) j) * ∑' k, a k := hcauchy.symm
    _ = _ := by rw [show (∑' k, a k) = 1 from (hasSum_one_poissonMeasure r).tsum_eq, mul_one]; rfl

private theorem integral_cos_even_pow (j : ℕ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ ^ (2*j)) =
      (2*Real.pi) * ((2*j)! : ℝ) / (4^j * (j ! : ℝ)^2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j+1) = 2*j+2 by omega, integral_cos_pow]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add]
    rw [ih]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
    field_simp
    ring

private noncomputable def angularSeriesTerm (a : ℝ) (j : ℕ) (θ : ℝ) : ℝ :=
  (-1)^j * (a * Real.cos θ)^(2*j) / ((2*j)! : ℝ)

private theorem summable_angularSeries_bound (a : ℝ) :
    Summable (fun j : ℕ => |a|^(2*j) / ((2*j)! : ℝ)) :=
  (Real.summable_pow_div_factorial |a|).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from fun i j h => by dsimp only at h; omega)

private theorem angularSeriesTerm_norm_le (a : ℝ) (j : ℕ) (θ : ℝ) :
    ‖angularSeriesTerm a j θ‖ ≤ |a|^(2*j) / ((2*j)! : ℝ) := by
  simp only [angularSeriesTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Real.norm_eq_abs, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) _

private theorem integral_angularSeriesTerm (a : ℝ) (j : ℕ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), angularSeriesTerm a j θ) =
      (2*Real.pi) * besselSeriesTerm (a^2/4) j := by
  have he : angularSeriesTerm a j =
      fun θ => ((-1)^j * a^(2*j) / ((2*j)! : ℝ)) * Real.cos θ^(2*j) := by
    funext θ
    simp only [angularSeriesTerm, mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_cos_even_pow, besselSeriesTerm,
    show -(a^2/4) = (-1) * (a^2/4) by ring]
  simp only [mul_pow, div_pow, ← pow_mul]
  field_simp

private theorem angularIntegral_eq_series (a : ℝ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (a * Real.cos θ)) / (2*Real.pi) =
      ∑' j, besselSeriesTerm (a^2/4) j := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2*Real.pi))
  have hFint (j : ℕ) : Integrable (angularSeriesTerm a j) μ := by
    have hc : Continuous (angularSeriesTerm a j) := by unfold angularSeriesTerm; fun_prop
    exact (hc.intervalIntegrable 0 (2*Real.pi)).1
  have hFsum : Summable (fun j => ∫ θ, ‖angularSeriesTerm a j θ‖ ∂μ) := by
    refine ((summable_angularSeries_bound a).mul_left (μ.real Set.univ)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro j
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono (hFint j).norm (integrable_const _) (angularSeriesTerm_norm_le a j)
  have he : (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (a * Real.cos θ)) =
      ∑' j, ∫ θ in (0 : ℝ)..(2*Real.pi), angularSeriesTerm a j θ := by
    simp only [intervalIntegral.integral_of_le hπ]
    trans ∫ θ, ∑' j, angularSeriesTerm a j θ ∂μ
    · congr 1
      funext θ
      exact Real.cos_eq_tsum _
    · exact (integral_tsum_of_summable_integral_norm hFint hFsum).symm
  rw [he]
  simp_rw [integral_angularSeriesTerm]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]

/-- The unbiasedness clause of Lemma 4 using the manuscript's angular integral
and Mathlib's Poisson law at rate `y/L`. -/
theorem ordinaryLaguerre_poisson_eq_angular {t y L : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hL : 0 < L) :
    (∫ k, ordinaryLaguerre k (L*t) ∂poissonMeasure ⟨y/L, div_nonneg hy hL.le⟩) =
      (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*Real.sqrt (t*y)*Real.cos θ)) /
        (2*Real.pi) := by
  let r : ℝ≥0 := ⟨y/L, div_nonneg hy hL.le⟩
  change (∫ k, ordinaryLaguerre k (L*t) ∂poissonMeasure r) = _
  rw [angularIntegral_eq_series]
  calc
    _ = ∑' j, besselSeriesTerm ((r : ℝ) * (L*t)) j := ordinaryLaguerre_poisson_eq_series r (L*t)
    _ = _ := by
      have hseries : (r : ℝ) * (L*t) = (2*Real.sqrt (t*y))^2/4 := by
        change y/L * (L*t) = _
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ht hy)]
        field_simp
        ring
      rw [hseries]

/-- Szegő, `Orthogonal Polynomials`, 4th ed. (1975), equation (7.21.3),
using the ordinary Laguerre normalization of equation (5.1.6) at α = 0.
This published inequality is an explicit hypothesis where used. -/
def SzegoLaguerreBound : Prop :=
  ∀ (k : ℕ) (u : ℝ), 0 ≤ u → Real.exp (-u/2) * |ordinaryLaguerre k u| ≤ 1

/-- The manuscript's form of the classical bound, conditional on Szegő (7.21.3). -/
theorem ordinaryLaguerre_abs_le_exp (hSzego : SzegoLaguerreBound) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) : |ordinaryLaguerre k u| ≤ Real.exp (u/2) := by
  have h := mul_le_mul_of_nonneg_left (hSzego k u hu) (Real.exp_pos (u/2)).le
  rwa [← mul_assoc, ← Real.exp_add, show u/2 + -u/2 = 0 by ring, Real.exp_zero,
    one_mul, mul_one] at h

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
