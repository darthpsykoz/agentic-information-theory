import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerrePoisson
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! The Laguerre transform of a Poisson mass, with its inverse test-function
identity and the resulting mixed-Poisson discrepancy. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Nat

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The same angular Bessel kernel as the entropy witness transform. -/
noncomputable def poissonBesselKernel (t y : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*Real.sqrt (t*y)*Real.cos θ)) / (2*Real.pi)

private theorem poissonBesselKernel_abs_le_one (t y : ℝ) : |poissonBesselKernel t y| ≤ 1 := by
  rw [poissonBesselKernel, abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  apply (div_le_one (by positivity)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => Real.cos (2*Real.sqrt (t*y)*Real.cos θ)) (a := 0) (b := 2*Real.pi) (C := 1)
    (fun θ _ => Real.abs_cos_le_one _)
  simpa [Real.norm_eq_abs, abs_of_pos (show 0 < 2*Real.pi by positivity)] using h

private theorem poissonBesselKernel_continuous : Continuous (fun p : ℝ × ℝ => poissonBesselKernel p.1 p.2) := by
  let F (p : (ℝ × ℝ) × ℝ) := Real.cos (2*Real.sqrt (p.1.1*p.1.2)*Real.cos p.2)
  have hf : Continuous F := by unfold F; fun_prop
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have hc : Continuous (fun p : ℝ × ℝ => ∫ θ in Icc (0 : ℝ) (2*Real.pi), F (p, θ)) :=
    continuous_parametric_integral_of_continuous (f := fun p θ => F (p,θ)) hf isCompact_Icc
  convert hc.div_const (2*Real.pi) using 1
  funext p
  rw [poissonBesselKernel, intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]

private theorem poissonBesselKernel_symm (t y : ℝ) : poissonBesselKernel t y = poissonBesselKernel y t := by
  simp only [poissonBesselKernel, mul_comm t y]

private theorem poissonBesselKernel_scale {L : ℝ} (hL : 0 < L) (t y : ℝ) :
    poissonBesselKernel t y = poissonBesselKernel (L*t) (y/L) := by
  have h : L*t*(y/L) = t*y := by field_simp [hL.ne']
  simp only [poissonBesselKernel, h]

private theorem poissonBesselKernel_series {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    poissonBesselKernel t x = ∑' j : ℕ, (-(t*x))^j/(j ! : ℝ)^2 := by
  let r : ℝ≥0 := ⟨x,hx⟩
  have h₁ : (∫ k, ordinaryLaguerre k t ∂poissonMeasure r) = poissonBesselKernel t x := by
    simpa only [div_one, one_mul, poissonBesselKernel, r] using
      ordinaryLaguerre_poisson_eq_angular ht hx (show 0 < (1 : ℝ) by norm_num)
  rw [← h₁, ordinaryLaguerre_poisson_eq_series]
  change (∑' j : ℕ, (-(x*t))^j/(j ! : ℝ)^2) = _
  simp only [mul_comm x t]

private theorem integrableOn_exponential_moment (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x^k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h

private theorem integral_exponential_moment (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x^k) = (k ! : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity),
    add_sub_cancel_right]
  simp only [Real.rpow_natCast]

/-- The point probability of count `k` at mean `y/L`, on the real entropy scale. -/
noncomputable def poissonTest (L : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(y/L)) * (y/L)^k / (k ! : ℝ)

private theorem poissonTest_one (k : ℕ) (x : ℝ) :
    poissonTest 1 k x = Real.exp (-x) * x^k / (k ! : ℝ) := by simp [poissonTest]

private theorem poissonTest_nonneg (L : ℝ) (k : ℕ) {y : ℝ}
    (hL : 0 < L) (hy : 0 ≤ y) : 0 ≤ poissonTest L k y := by
  unfold poissonTest
  positivity

private theorem poissonTest_le_one (L : ℝ) (k : ℕ) {y : ℝ}
    (hL : 0 < L) (hy : 0 ≤ y) : poissonTest L k y ≤ 1 := by
  let r : ℝ≥0 := ⟨y/L, div_nonneg hy hL.le⟩
  have h : (poissonMeasure r).real {k} ≤ 1 := measureReal_le_one
  rw [poissonMeasure_real_singleton] at h
  exact h

private noncomputable def poissonBesselSeriesTerm (k j : ℕ) (u x : ℝ) : ℝ :=
  (poissonTest 1 k x) * (-(u*x))^j/(j ! : ℝ)^2

private theorem poissonBesselSeriesTerm_factor (k j : ℕ) (u x : ℝ) :
    poissonBesselSeriesTerm k j u x =
      ((-u)^j / ((k ! : ℝ)*(j ! : ℝ)^2)) * (Real.exp (-x) * x^(k+j)) := by
  rw [poissonBesselSeriesTerm, poissonTest_one, ← neg_mul, mul_pow, pow_add]
  ring

private theorem choose_factorial_ratio (k j : ℕ) :
    ((k+j)! : ℝ) / ((k ! : ℝ)*(j ! : ℝ)^2) =
      ((k+j).choose j : ℝ) / (j ! : ℝ) := by
  have h : ((k+j).choose j : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((k+j)! : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  rw [← h]
  field_simp

private theorem integral_poissonBesselSeriesTerm (k j : ℕ) (u : ℝ) :
    (∫ x in Ioi (0 : ℝ), poissonBesselSeriesTerm k j u x) =
      ((k+j).choose j : ℝ) * ((-u)^j / (j ! : ℝ)) := by
  simp_rw [poissonBesselSeriesTerm_factor]
  rw [integral_const_mul, integral_exponential_moment]
  rw [show (-u)^j / ((k ! : ℝ) * (j ! : ℝ)^2) * ((k+j)! : ℝ) =
    (-u)^j * (((k+j)! : ℝ) / ((k ! : ℝ)*(j ! : ℝ)^2)) by ring, choose_factorial_ratio]
  ring

private theorem poissonBesselSeriesTerm_integrable (k j : ℕ) (u : ℝ) :
    IntegrableOn (poissonBesselSeriesTerm k j u) (Ioi 0) := by
  have he : poissonBesselSeriesTerm k j u =
      fun x => ((-u)^j / ((k ! : ℝ)*(j ! : ℝ)^2)) * (Real.exp (-x) * x^(k+j)) :=
    funext (poissonBesselSeriesTerm_factor k j u)
  rw [he]
  exact (integrableOn_exponential_moment (k+j)).const_mul _

private theorem summable_poissonBesselSeries_integral_norm (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun j => ∫ x in Ioi (0 : ℝ), ‖poissonBesselSeriesTerm k j u x‖) := by
  refine ((Real.summable_pow_div_factorial (2*u)).mul_left (2^k)).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro j
  have he : (∫ x in Ioi (0 : ℝ), ‖poissonBesselSeriesTerm k j u x‖) =
      ((k+j).choose j : ℝ) * (u^j / (j ! : ℝ)) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), (u^j / ((k ! : ℝ)*(j ! : ℝ)^2)) *
          (Real.exp (-x) * x^(k+j)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change ‖poissonBesselSeriesTerm k j u x‖ = _
        rw [poissonBesselSeriesTerm_factor, norm_mul, norm_div, norm_pow, norm_neg,
          Real.norm_of_nonneg hu, Real.norm_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)*(j ! : ℝ)^2),
          Real.norm_of_nonneg (by have hx₀ : 0 ≤ x := (mem_Ioi.mp hx).le; positivity)]
      _ = _ := by
        rw [integral_const_mul, integral_exponential_moment,
          show u^j / ((k ! : ℝ)*(j ! : ℝ)^2) * ((k+j)! : ℝ) =
            u^j * (((k+j)! : ℝ) / ((k ! : ℝ)*(j ! : ℝ)^2)) by ring, choose_factorial_ratio]
        ring
  rw [he]
  have hchoose : ((k+j).choose j : ℝ) ≤ (2 : ℝ)^(k+j) := by
    exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le ((k+j).choose i))
      (Finset.mem_range.mpr (show j < k+j+1 by omega))).trans_eq (Nat.sum_range_choose (k+j))
  calc
    _ ≤ (2 : ℝ)^(k+j) * (u^j / (j ! : ℝ)) :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = _ := by rw [pow_add, mul_pow]; ring

/-- Evaluation of the Laguerre--Poisson transform at unit scale up to the
absolutely convergent coefficient series. -/
theorem poissonBesselIntegral_one_eq_series (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Ioi (0 : ℝ), poissonTest 1 k x * poissonBesselKernel u x) =
      ∑' j : ℕ, ((k+j).choose j : ℝ) * ((-u)^j / (j ! : ℝ)) := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑' j : ℕ, poissonBesselSeriesTerm k j u x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change poissonTest 1 k x * poissonBesselKernel u x = ∑' j : ℕ, poissonBesselSeriesTerm k j u x
      rw [poissonBesselKernel_series hu (mem_Ioi.mp hx).le, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [poissonBesselSeriesTerm, mul_div_assoc]
    _ = ∑' j : ℕ, ∫ x in Ioi (0 : ℝ), poissonBesselSeriesTerm k j u x :=
      (integral_tsum_of_summable_integral_norm (fun j => poissonBesselSeriesTerm_integrable k j u)
        (summable_poissonBesselSeries_integral_norm k hu)).symm
    _ = _ := tsum_congr (fun j => integral_poissonBesselSeriesTerm k j u)

private noncomputable def signedLaguerreCoeff (k : ℕ) (u : ℝ) (m : ℕ) :=
  (k.choose m : ℝ) * ((-u)^m / (m ! : ℝ))

private theorem summable_norm_signedLaguerreCoeff (k : ℕ) (u : ℝ) :
    Summable (fun m => ‖signedLaguerreCoeff k u m‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (k+1))
  intro m hm
  simp [signedLaguerreCoeff, Nat.choose_eq_zero_of_lt (by simpa using hm : k < m)]

private theorem tsum_signedLaguerreCoeff (k : ℕ) (u : ℝ) :
    (∑' m, signedLaguerreCoeff k u m) = ordinaryLaguerre k u := by
  rw [tsum_eq_sum (s := Finset.range (k+1))]
  · rfl
  intro m hm
  simp [signedLaguerreCoeff, Nat.choose_eq_zero_of_lt (by simpa using hm : k < m)]

private theorem exponential_laguerre_convolution (k j : ℕ) (u : ℝ) :
    ((k+j).choose j : ℝ) * ((-u)^j / (j ! : ℝ)) =
      ∑ p ∈ Finset.antidiagonal j, signedLaguerreCoeff k u p.1 * ((-u)^p.2 / (p.2 ! : ℝ)) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  have hsub : j-p.2 = p.1 := by omega
  have hchoose : (j.choose p.2 : ℝ) * (p.2 ! : ℝ) * (p.1 ! : ℝ) = (j ! : ℝ) := by
    exact_mod_cast (by
      simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial (show p.2 ≤ j by omega))
  have hratio : (j.choose p.2 : ℝ) / (j ! : ℝ) = 1 / ((p.2 ! : ℝ) * (p.1 ! : ℝ)) := by
    field_simp
    linear_combination hchoose
  have hpow : (-u)^j = (-u)^p.1 * (-u)^p.2 := by rw [← pow_add, hp']
  push_cast
  rw [signedLaguerreCoeff, hpow]
  calc
    _ = (k.choose p.1 : ℝ) * (((-u)^p.1 * (-u)^p.2) * ((j.choose p.2 : ℝ)/(j ! : ℝ))) := by ring
    _ = _ := by rw [hratio]; ring

private theorem poissonBesselIntegral_one (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Ioi (0 : ℝ), poissonTest 1 k x * poissonBesselKernel u x) =
      Real.exp (-u) * ordinaryLaguerre k u := by
  have hs : Summable (fun j : ℕ => ‖(-u)^j / (j ! : ℝ)‖) := by
    simpa only [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Nat.abs_cast] using
      Real.summable_pow_div_factorial |u|
  have hp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_signedLaguerreCoeff k u) hs
  rw [tsum_signedLaguerreCoeff, (NormedSpace.expSeries_div_hasSum_exp (-u)).tsum_eq,
    ← Real.exp_eq_exp_ℝ] at hp
  rw [poissonBesselIntegral_one_eq_series k hu]
  simp_rw [exponential_laguerre_convolution]
  rw [← hp, mul_comm]

/-- The direct Bessel transform of the count likelihood, with the exact
factor and scale in the numbered discrepancy lemma. -/
theorem poissonBesselIntegral {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (k : ℕ) :
    (∫ y in Ioi (0 : ℝ), poissonTest L k y * poissonBesselKernel t y) =
      L * Real.exp (-(L*t)) * ordinaryLaguerre k (L*t) := by
  let F (x : ℝ) := poissonTest 1 k x * poissonBesselKernel (L*t) x
  calc
    _ = ∫ y in Ioi (0 : ℝ), F (y*L⁻¹) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      change poissonTest L k y * poissonBesselKernel t y = F (y*L⁻¹)
      rw [poissonBesselKernel_scale hL]
      simp [F, poissonTest, div_eq_mul_inv]
    _ = _ := by
      rw [integral_comp_mul_right_Ioi F 0 (inv_pos.mpr hL), zero_mul, inv_inv, smul_eq_mul]
      unfold F
      rw [poissonBesselIntegral_one k (mul_nonneg hL.le ht), mul_assoc]

private theorem signedLaguerreCoeff_sum_extend {j k : ℕ} (hjk : j ≤ k) (u : ℝ) :
    ordinaryLaguerre j u = ∑ m ∈ Finset.range (k+1), signedLaguerreCoeff j u m := by
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m _ hm
  simp [Nat.choose_eq_zero_of_lt (by simpa using hm : j < m)]

private theorem laguerre_alternating_coeff {k m : ℕ} (hm : m ≤ k) :
    (∑ j ∈ Finset.range (k+1), ((-1 : ℝ)^j * (k.choose j : ℝ)) * (j.choose m : ℝ)) =
      if m = k then (-1 : ℝ)^k else 0 := by
  calc
    _ = ∑ j ∈ Finset.Ico m (k+1), ((-1 : ℝ)^j * (k.choose j : ℝ)) * (j.choose m : ℝ) := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      · intro j hj hj'
        have hjm : j < m := by
          have := Finset.mem_range.mp hj
          rw [Finset.mem_Ico] at hj'
          omega
        simp [Nat.choose_eq_zero_of_lt hjm]
    _ = ((-1 : ℝ)^m * (k.choose m : ℝ)) *
        ∑ j ∈ Finset.range (k-m+1), (-1 : ℝ)^j * ((k-m).choose j : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show k+1-m = k-m+1 by omega]
      apply Finset.sum_congr rfl
      intro j _
      have hc : (k.choose (m+j) : ℝ) * ((m+j).choose m : ℝ) =
          (k.choose m : ℝ) * ((k-m).choose j : ℝ) := by
        exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
          (Nat.choose_mul (n := k) (k := m+j) (s := m) (by omega)))
      rw [pow_add, mul_assoc, hc]
      ring
    _ = _ := by
      have h : (∑ j ∈ Finset.range (k-m+1), (-1 : ℝ)^j * ((k-m).choose j : ℝ)) =
          if k-m = 0 then 1 else 0 := by
        exact_mod_cast (Int.alternating_sum_range_choose (n := k-m))
      by_cases he : m = k
      · subst m
        simp
      · simp [h, he, show k-m ≠ 0 by omega]

private theorem laguerre_binomial_inversion (k : ℕ) (u : ℝ) :
    (∑ j ∈ Finset.range (k+1), ((k.choose j : ℝ) * (-1)^j) * ordinaryLaguerre j u) =
      u^k / (k ! : ℝ) := by
  calc
    _ = ∑ j ∈ Finset.range (k+1), ∑ m ∈ Finset.range (k+1),
        (((-1 : ℝ)^j * (k.choose j : ℝ)) * (j.choose m : ℝ)) * ((-u)^m / (m ! : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [signedLaguerreCoeff_sum_extend (j := j) (k := k) (Finset.mem_range_succ_iff.mp hj), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold signedLaguerreCoeff
      ring
    _ = ∑ m ∈ Finset.range (k+1), (if m = k then (-1 : ℝ)^k else 0) * ((-u)^m / (m ! : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_mul, laguerre_alternating_coeff (by have := Finset.mem_range.mp hm; omega)]
    _ = _ := by
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        rw [← mul_div_assoc, ← mul_pow]
        simp
      · intro m _ hmk
        simp [hmk]
      · simp

/-- The spectral test paired with the Poisson likelihood. -/
noncomputable def laguerreSpectralTest (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  L * Real.exp (-(L*t)) * ordinaryLaguerre k (L*t)

private theorem poissonTest_integrableOn {L : ℝ} (hL : 0 < L) (k : ℕ) :
    IntegrableOn (poissonTest L k) (Ioi 0) := by
  have h : IntegrableOn (poissonTest 1 k) (Ioi 0) := by
    rw [show poissonTest 1 k = fun x => Real.exp (-x) * x^k / (k ! : ℝ) by
      exact funext (poissonTest_one k)]
    exact (integrableOn_exponential_moment k).div_const _
  have hs := (integrableOn_Ioi_comp_mul_right_iff (poissonTest 1 k) 0 (inv_pos.mpr hL)).2
    (by simpa only [zero_mul] using h)
  rw [show poissonTest L k = fun x => poissonTest 1 k (x*L⁻¹) by
    funext x
    rw [poissonTest_one, poissonTest, div_eq_mul_inv x L]]
  exact hs

private theorem laguerreSpectralTest_eq_sum (L : ℝ) (k : ℕ) (t : ℝ) :
    laguerreSpectralTest L k t =
      L * ∑ j ∈ Finset.range (k+1), ((k.choose j : ℝ) * (-1)^j) * poissonTest L⁻¹ j t := by
  rw [laguerreSpectralTest, ordinaryLaguerre, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [poissonTest, div_inv_eq_mul, mul_comm t L, show -(L*t) = (-1)*(L*t) by ring,
    mul_pow]
  simp only [neg_one_mul]
  ring

private theorem laguerreSpectralTest_integrableOn {L : ℝ} (hL : 0 < L) (k : ℕ) :
    IntegrableOn (laguerreSpectralTest L k) (Ioi 0) := by
  have h := integrable_finsetSum (Finset.range (k+1))
    (fun j _ => (poissonTest_integrableOn (inv_pos.mpr hL) j).const_mul
      ((k.choose j : ℝ) * (-1)^j))
  have he : laguerreSpectralTest L k = fun t =>
      L * ∑ j ∈ Finset.range (k+1), ((k.choose j : ℝ) * (-1)^j) * poissonTest L⁻¹ j t :=
    funext (laguerreSpectralTest_eq_sum L k)
  rw [he]
  exact h.const_mul L

private theorem integrableOn_mul_poissonBesselKernel {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (y : ℝ) :
    IntegrableOn (fun t => f t * poissonBesselKernel t y) (Ioi 0) := by
  have hEmb : Continuous (fun t : ℝ => (t, y)) := continuous_id.prodMk continuous_const
  have hJ : Continuous (fun t : ℝ => poissonBesselKernel t y) := by
    change Continuous ((fun p : ℝ × ℝ => poissonBesselKernel p.1 p.2) ∘ (fun t => (t, y)))
    exact poissonBesselKernel_continuous.comp hEmb
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hJ.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul, Real.norm_eq_abs (poissonBesselKernel t y)]
    exact mul_le_of_le_one_right (norm_nonneg _) (poissonBesselKernel_abs_le_one t y)

/-- The second Bessel transform returns the Poisson likelihood.  The proof
uses finite binomial inversion of the Laguerre polynomial basis. -/
theorem laguerreSpectralTest_inverse {L y : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), laguerreSpectralTest L k t * poissonBesselKernel t y) =
      poissonTest L k y := by
  let f (j : ℕ) (t : ℝ) := ((k.choose j : ℝ) * (-1)^j) *
    (poissonTest L⁻¹ j t * poissonBesselKernel t y)
  have hf (j : ℕ) (_ : j ∈ Finset.range (k+1)) :
      Integrable (f j) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_mul_poissonBesselKernel (poissonTest_integrableOn (inv_pos.mpr hL) j) y).const_mul _
  calc
    _ = ∫ t in Ioi (0 : ℝ), L * ∑ j ∈ Finset.range (k+1), f j t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change laguerreSpectralTest L k t * poissonBesselKernel t y = _
      rw [laguerreSpectralTest_eq_sum, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    _ = L * ∑ j ∈ Finset.range (k+1), ∫ t in Ioi (0 : ℝ), f j t := by
      rw [integral_const_mul, integral_finsetSum _ hf]
    _ = L * ∑ j ∈ Finset.range (k+1), ((k.choose j : ℝ) * (-1)^j) *
        (L⁻¹ * Real.exp (-(L⁻¹*y)) * ordinaryLaguerre j (L⁻¹*y)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, integral_const_mul, poissonBesselKernel_symm _ y]
      rw [poissonBesselIntegral (inv_pos.mpr hL) hy]
    _ = _ := by
      simp_rw [show ∀ j : ℕ, ((k.choose j : ℝ) * (-1)^j) *
          (L⁻¹ * Real.exp (-(L⁻¹*y)) * ordinaryLaguerre j (L⁻¹*y)) =
          (L⁻¹ * Real.exp (-(L⁻¹*y))) *
          (((k.choose j : ℝ) * (-1)^j) * ordinaryLaguerre j (L⁻¹*y)) by intro j; ring]
      rw [← Finset.mul_sum, laguerre_binomial_inversion, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hL.ne', one_mul]
      simp only [poissonTest, div_eq_mul_inv, mul_comm L⁻¹ y, mul_assoc]

/-- The count mass of a mixture of Poisson distributions with mean (y/L). -/
noncomputable def mixedPoissonMass (π : Measure ℝ≥0) (L : ℝ) (k : ℕ) : ℝ :=
  ∫ y, poissonTest L k y ∂π

theorem mixedPoissonMass_eq_poissonMeasure_singleton (π : Measure ℝ≥0) {L : ℝ} (hL : 0 < L)
    (k : ℕ) :
    mixedPoissonMass π L k =
      ∫ y : ℝ≥0, (poissonMeasure ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩).real {k} ∂π := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
    change poissonTest L k y = (poissonMeasure r).real {k}
    rw [poissonMeasure_real_singleton]
    rfl

private theorem poissonTest_integrable {L : ℝ} (hL : 0 < L) (k : ℕ)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun y : ℝ≥0 => poissonTest L k y) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold poissonTest
    fun_prop
  · exact Filter.Eventually.of_forall fun y => by
      change ‖poissonTest L k y‖ ≤ 1
      rw [Real.norm_of_nonneg (poissonTest_nonneg L k hL y.coe_nonneg)]
      exact poissonTest_le_one L k hL y.coe_nonneg

/-- The angular Bessel transform of a finite signed measure. -/
noncomputable def poissonWitnessTransform (σ : SignedMeasure ℝ≥0) (t : ℝ) : ℝ :=
  (∫ y : ℝ≥0, poissonBesselKernel t y ∂σ.toJordanDecomposition.posPart) -
    ∫ y : ℝ≥0, poissonBesselKernel t y ∂σ.toJordanDecomposition.negPart

private theorem mixedPoissonMass_spectral {L : ℝ} (hL : 0 < L) (k : ℕ)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    let f (t : ℝ) := (∫ y : ℝ≥0, poissonBesselKernel t y ∂μ) * laguerreSpectralTest L k t
    IntegrableOn f (Ioi 0) ∧
      mixedPoissonMass μ L k = ∫ t in Ioi (0 : ℝ), f t := by
  let κ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : ℝ × ℝ≥0) := poissonBesselKernel p.1 p.2 * laguerreSpectralTest L k p.1
  have hF : Integrable F (κ.prod μ) := by
    have hEmb : Continuous (fun p : ℝ × ℝ≥0 => (p.1, (p.2 : ℝ))) :=
      continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd)
    have hJ : Measurable (fun p : ℝ × ℝ≥0 => poissonBesselKernel p.1 p.2) :=
      (poissonBesselKernel_continuous.comp hEmb).measurable
    have hB : Integrable (fun p : ℝ × ℝ≥0 => laguerreSpectralTest L k p.1) (κ.prod μ) :=
      (laguerreSpectralTest_integrableOn hL k).comp_fst μ
    refine hB.norm.mono' (hJ.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun p => by
      change ‖F p‖ ≤ ‖laguerreSpectralTest L k p.1‖
      change ‖poissonBesselKernel p.1 p.2 * laguerreSpectralTest L k p.1‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (poissonBesselKernel p.1 p.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (poissonBesselKernel_abs_le_one p.1 p.2)
  have houter (t : ℝ) :
      (∫ y : ℝ≥0, F (t,y) ∂μ) =
        (∫ y : ℝ≥0, poissonBesselKernel t y ∂μ) * laguerreSpectralTest L k t := by
    change (∫ y : ℝ≥0, poissonBesselKernel t y * laguerreSpectralTest L k t ∂μ) = _
    exact integral_mul_const (μ := μ) (laguerreSpectralTest L k t)
      (fun y : ℝ≥0 => poissonBesselKernel t y)
  constructor
  · exact hF.integral_prod_left.congr (Filter.Eventually.of_forall houter)
  calc
    _ = ∫ y : ℝ≥0, (∫ t, F (t,y) ∂κ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simpa only [F, mul_comm (poissonBesselKernel _ _)] using
          (laguerreSpectralTest_inverse hL y.coe_nonneg k).symm
    _ = ∫ t, (∫ y : ℝ≥0, F (t,y) ∂μ) ∂κ :=
      (integral_prod_symm F hF).symm.trans (integral_prod F hF)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall houter)

private theorem mixedPoissonMass_add_common {L : ℝ} (hL : 0 < L) (k : ℕ)
    (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mixedPoissonMass ((2 : ℝ≥0) • μ + ν) L k =
      2 * mixedPoissonMass μ L k + mixedPoissonMass ν L k := by
  unfold mixedPoissonMass
  rw [integral_add_measure ((poissonTest_integrable hL k μ).smul_measure_nnreal (c := 2))
    (poissonTest_integrable hL k ν), integral_smul_nnreal_measure]
  rfl

/-- Lemma 6 for the mixed Poisson probabilities of the two actual priors.
The common finite measure can be the heavy-tailed component plus the shared
atom at zero.  The identity already holds for any finite signed witness
whose angular Bessel transform vanishes away from the prescribed interval. -/
theorem mixedPoissonMass_discrepancy (σ : SignedMeasure ℝ≥0)
    (common : Measure ℝ≥0) [IsFiniteMeasure common] {L b B : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0) (k : ℕ) :
    mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) L k -
      mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) L k =
        2*L * ∫ t in b..B, poissonWitnessTransform σ t * Real.exp (-(L*t)) *
          ordinaryLaguerre k (L*t) := by
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  let f (t : ℝ) := poissonWitnessTransform σ t * laguerreSpectralTest L k t
  have hp := mixedPoissonMass_spectral hL k μ
  have hn := mixedPoissonMass_spectral hL k ν
  have hs : mixedPoissonMass μ L k - mixedPoissonMass ν L k =
      ∫ t in Ioi (0 : ℝ), f t := by
    rw [hp.2, hn.2, ← integral_sub hp.1 hn.1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      unfold f poissonWitnessTransform μ ν
      rw [sub_mul]
  have ht : (∫ t in Ioi (0 : ℝ), f t) = ∫ t in b..B, f t := by
    rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => hb.trans_le (mem_Icc.mp ht).1) ?_
    intro t ht
    simp [f, hgap t ht.2]
  change mixedPoissonMass ((2 : ℝ≥0) • μ + common) L k -
    mixedPoissonMass ((2 : ℝ≥0) • ν + common) L k = _
  rw [mixedPoissonMass_add_common hL, mixedPoissonMass_add_common hL,
    show ∀ x y c : ℝ, (2*x+c)-(2*y+c) = 2*(x-y) by intros; ring, hs, ht]
  have hf (t : ℝ) : f t =
      L * (poissonWitnessTransform σ t * Real.exp (-(L*t)) * ordinaryLaguerre k (L*t)) := by
    unfold f laguerreSpectralTest
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul, mul_assoc]

run_cmd do
  for declaration in #[``poissonBesselKernel, ``poissonTest, ``poissonBesselIntegral_one_eq_series,
      ``poissonBesselIntegral, ``laguerreSpectralTest, ``laguerreSpectralTest_inverse,
      ``mixedPoissonMass, ``mixedPoissonMass_eq_poissonMeasure_singleton, ``poissonWitnessTransform,
      ``mixedPoissonMass_discrepancy] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
