import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreSzego
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Moments.Variance
import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeakSupport.ConditionalEntropy
import Mathlib.Tactic

/-! The low-frequency increment of the Laguerre entropy estimator. -/

open MeasureTheory Set
open scoped ENNReal NNReal
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
  (poisson_formula poisson_hasSum_mean poisson_hasSum_second poisson_hasSum_variance poisson_hasSum_fourthCentral)
open scoped BigOperators Nat Interval

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem ordinaryLaguerre_sum_extended (k n : ℕ) (h : k ≤ n) (u : ℝ) :
    (∑ j ∈ Finset.range (n+1), (k.choose j : ℝ) * ((-u)^j / (j ! : ℝ))) =
      ordinaryLaguerre k u := by
  unfold ordinaryLaguerre
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro j _ hj
  have hj' : k < j := by rw [Finset.mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt hj']

private theorem sum_choose_eq_choose_succ (k m : ℕ) :
    (∑ j ∈ Finset.range k, j.choose m) = k.choose (m+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; exact add_comm _ _

private theorem ordinaryLaguerre_sub_one (k : ℕ) (u : ℝ) :
    ordinaryLaguerre k u - 1 =
      ∑ j ∈ Finset.range k, (k.choose (j+1) : ℝ) * ((-u)^(j+1) / ((j+1)! : ℝ)) := by
  unfold ordinaryLaguerre
  rw [Finset.sum_range_succ']
  simp

/-- Pascal's identity gives the one-step difference of the actual ordinary
Laguerre polynomials in the manuscript's normalization. -/
theorem ordinaryLaguerre_succ_sub (k : ℕ) (u : ℝ) :
    ordinaryLaguerre (k+1) u - ordinaryLaguerre k u =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((-u)^(j+1) / ((j+1)! : ℝ)) := by
  have he : ordinaryLaguerre k u - 1 =
      ∑ j ∈ Finset.range (k+1), (k.choose (j+1) : ℝ) * ((-u)^(j+1) / ((j+1)! : ℝ)) := by
    rw [ordinaryLaguerre_sub_one, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp
  calc
    _ = (ordinaryLaguerre (k+1) u - 1) - (ordinaryLaguerre k u - 1) := by ring
    _ = _ := by
      rw [ordinaryLaguerre_sub_one (k+1) u, he, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- The hockey-stick identity expresses the increment as the negative
argument times the average of all preceding Laguerre polynomials. -/
theorem ordinaryLaguerre_succ_sub_eq_average (k : ℕ) (u : ℝ) :
    ordinaryLaguerre (k+1) u - ordinaryLaguerre k u =
      (-u / (k+1 : ℝ)) * ∑ j ∈ Finset.range (k+1), ordinaryLaguerre j u := by
  have hs :
      (∑ j ∈ Finset.range (k+1), ordinaryLaguerre j u) =
        ∑ m ∈ Finset.range (k+1), ((k+1).choose (m+1) : ℝ) * ((-u)^m / (m ! : ℝ)) := by
    calc
      _ = ∑ j ∈ Finset.range (k+1), ∑ m ∈ Finset.range (k+1),
          (j.choose m : ℝ) * ((-u)^m / (m ! : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (ordinaryLaguerre_sum_extended j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) u).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_choose_eq_choose_succ]
  rw [ordinaryLaguerre_succ_sub, hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hchoose : (k+1 : ℝ) * (k.choose j : ℝ) = ((k+1).choose (j+1) : ℝ) * (j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  linear_combination (-u)^j * (-u) * hchoose

private theorem ordinaryLaguerre_remainder_one (k : ℕ) (u : ℝ) :
    ordinaryLaguerre k u - 1 =
      u * ∑ j ∈ Finset.range k, (k.choose (j+1) : ℝ) *
        ((-1 : ℝ)^(j+1) * u^j / ((j+1)! : ℝ)) := by
  rw [ordinaryLaguerre_sub_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_eq_neg_one_mul, mul_pow, pow_succ u]
  ring

private theorem ordinaryLaguerre_remainder_two (k : ℕ) (u : ℝ) :
    ordinaryLaguerre k u - 1 + (k : ℝ)*u =
      u^2 * ∑ j ∈ Finset.range (k-1), (k.choose (j+2) : ℝ) *
        ((-1 : ℝ)^(j+2) * u^j / ((j+2)! : ℝ)) := by
  cases k with
  | zero => simp [ordinaryLaguerre]
  | succ k =>
    rw [ordinaryLaguerre_sub_one, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      mul_neg, Nat.add_sub_cancel]
    have h : (∑ j ∈ Finset.range k, ((k+1).choose (j+1+1) : ℝ) *
          ((-u)^(j+1+1) / ((j+1+1)! : ℝ))) =
        u^2 * ∑ j ∈ Finset.range k, ((k+1).choose (j+2) : ℝ) *
          ((-1 : ℝ)^(j+2) * u^j / ((j+2)! : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show j+1+1 = j+2 by omega, neg_eq_neg_one_mul, mul_pow, pow_add u]
      ring
    rw [h]
    ring

private theorem laguerreQuotient_intervalIntegrable (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => (ordinaryLaguerre k u - 1)/u) volume a b := by
  let p (u : ℝ) := ∑ j ∈ Finset.range k, (k.choose (j+1) : ℝ) *
        ((-1 : ℝ)^(j+1) * u^j / ((j+1)! : ℝ))
  have hp : Continuous p := by
    unfold p
    apply continuous_finsetSum _ fun j _ => by fun_prop
  refine (hp.intervalIntegrable a b).congr_ae ?_
  rw [uIoc_of_le hab]
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  change p u = (ordinaryLaguerre k u - 1) / u
  rw [ordinaryLaguerre_remainder_one]
  exact (mul_div_cancel_left₀ _ (ha.trans_lt hu.1).ne').symm

private theorem laguerreLowKernel_intervalIntegrable (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => (ordinaryLaguerre k u - 1 + (k : ℝ)*u)/u^2) volume a b := by
  let p (u : ℝ) := ∑ j ∈ Finset.range (k-1), (k.choose (j+2) : ℝ) *
        ((-1 : ℝ)^(j+2) * u^j / ((j+2)! : ℝ))
  have hp : Continuous p := by
    unfold p
    apply continuous_finsetSum _ fun j _ => by fun_prop
  refine (hp.intervalIntegrable a b).congr_ae ?_
  rw [uIoc_of_le hab]
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  change p u = (ordinaryLaguerre k u - 1 + (k : ℝ)*u) / u^2
  rw [ordinaryLaguerre_remainder_two]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (ha.trans_lt hu.1).ne')).symm

/-- The low-frequency estimator `D(k)` from the printed variance proof. -/
noncomputable def laguerreLowEstimator (L : ℝ) (k : ℕ) : ℝ :=
  L * ∫ u in (0 : ℝ)..1, (ordinaryLaguerre k u - 1 + (k : ℝ)*u)/u^2

/-- Exact finite-difference formula for the low-frequency estimator. -/
theorem laguerreLowEstimator_succ_sub (L : ℝ) (k : ℕ) :
    laguerreLowEstimator L (k+1) - laguerreLowEstimator L k =
      (-L / (k+1 : ℝ)) *
        ∑ j ∈ Finset.range (k+1), ∫ u in (0 : ℝ)..1, (ordinaryLaguerre j u - 1)/u := by
  unfold laguerreLowEstimator
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (laguerreLowKernel_intervalIntegrable (k+1) le_rfl zero_le_one)
    (laguerreLowKernel_intervalIntegrable k le_rfl zero_le_one)]
  have he :
      (∫ u in (0 : ℝ)..1,
        (ordinaryLaguerre (k+1) u - 1 + ((k+1 : ℕ) : ℝ)*u)/u^2 -
          (ordinaryLaguerre k u - 1 + (k : ℝ)*u)/u^2) =
        ∫ u in (0 : ℝ)..1, (-1 / (k+1 : ℝ)) *
          ∑ j ∈ Finset.range (k+1), (ordinaryLaguerre j u - 1)/u := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    rw [← sub_div, show ordinaryLaguerre (k+1) u - 1 + ((k+1 : ℕ) : ℝ)*u -
      (ordinaryLaguerre k u - 1 + (k : ℝ)*u) =
      (ordinaryLaguerre (k+1) u - ordinaryLaguerre k u) + u by push_cast; ring,
      ordinaryLaguerre_succ_sub_eq_average, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [hu.1.ne']
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => laguerreQuotient_intervalIntegrable j le_rfl zero_le_one)]
  ring

private theorem ordinaryLaguerre_abs_sub_one_small (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ)*u ≤ 1) : |ordinaryLaguerre k u - 1| ≤ 3 * ((k : ℝ)*u) := by
  rw [ordinaryLaguerre_sub_one]
  let A (j : ℕ) := (k.choose (j+1) : ℝ) * ((-u)^(j+1) / ((j+1)! : ℝ))
  change |∑ j ∈ Finset.range k, A j| ≤ _
  have hterm (j : ℕ) : |A j| ≤ ((k : ℝ)*u) * (1 / ((j+1)! : ℝ)) := by
    simp only [A, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_of_nonneg hu]
    simp only [div_eq_mul_inv, one_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hchoose : (k.choose (j+1) : ℝ) ≤ (k : ℝ)^(j+1) := by
      exact_mod_cast Nat.choose_le_pow k (j+1)
    calc
      _ ≤ (k : ℝ)^(j+1) * u^(j+1) :=
        mul_le_mul_of_nonneg_right hchoose (pow_nonneg hu _)
      _ = ((k : ℝ)*u)^(j+1) := (mul_pow _ _ _).symm
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) hu)
          (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg k) hu) hku)
  have hsum : (∑ j ∈ Finset.range k, 1 / ((j+1)! : ℝ)) ≤ 3 := by
    have h : HasSum (fun j : ℕ => 1 / (j ! : ℝ)) (Real.exp 1) := by
      simpa only [one_pow, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    have h₁ := h.summable.sum_le_tsum (Finset.range (k+1)) (fun j _ => by positivity)
    rw [h.tsum_eq, Finset.sum_range_succ'] at h₁
    have h₀ : 0 ≤ 1 / (0 ! : ℝ) := by positivity
    linarith [Real.exp_one_lt_three]
  calc
    _ ≤ ∑ j ∈ Finset.range k, |A j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, ((k : ℝ)*u) * (1 / ((j+1)! : ℝ)) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg k) hu)

/-- The sharp two-scale bound used to integrate the Laguerre increment in
the low-frequency estimator. The large-argument case uses the proved Szegő bound. -/
theorem ordinaryLaguerre_abs_sub_one_le (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    |ordinaryLaguerre k u - 1| ≤ 3 * min ((k : ℝ)*u) 1 := by
  by_cases hk : (k : ℝ)*u ≤ 1
  · rw [min_eq_left hk]
    exact ordinaryLaguerre_abs_sub_one_small k hu hk
  · rw [min_eq_right (le_of_not_ge hk)]
    have hp := ordinaryLaguerre_abs_le_exp k hu
    have he : Real.exp (1/2) < 2 := by
      have h : Real.exp (1/2)^2 = Real.exp 1 := by
        rw [pow_two, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos (1/2)]
    have hl := Real.exp_le_exp.mpr (show u/2 ≤ 1/2 by linarith)
    linarith [abs_sub (ordinaryLaguerre k u) (1 : ℝ), abs_one (α := ℝ)]

private theorem laguerreQuotient_intervalBound {k : ℕ}
    (hk : 0 < k) :
    (∫ u in (0 : ℝ)..1, |(ordinaryLaguerre k u - 1)/u|) ≤
      3 * (1 + Real.log (k : ℝ)) := by
  let a : ℝ := (k : ℝ)⁻¹
  let f (u : ℝ) := |(ordinaryLaguerre k u - 1)/u|
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha₀ : 0 < a := inv_pos.mpr hk₀
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hk₁
  have hl : IntervalIntegrable f volume 0 a :=
    (laguerreQuotient_intervalIntegrable k le_rfl ha₀.le).abs
  have hr : IntervalIntegrable f volume a 1 :=
    (laguerreQuotient_intervalIntegrable k ha₀.le ha₁).abs
  have h₀ : (∫ u in (0 : ℝ)..a, f u) ≤ ∫ _ in (0 : ℝ)..a, (3 * (k : ℝ)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha₀.le hl (intervalIntegrable_const)
    intro u hu
    have habs := ordinaryLaguerre_abs_sub_one_le k hu.1.le (hu.2.le.trans ha₁)
    have hle := habs.trans (mul_le_mul_of_nonneg_left (min_le_left ((k : ℝ)*u) (1 : ℝ)) (by norm_num))
    dsimp [f]
    rw [abs_div, abs_of_pos hu.1]
    apply (div_le_iff₀ hu.1).mpr
    simpa only [mul_assoc] using hle
  have hinv : IntervalIntegrable (fun u : ℝ => 3 * u⁻¹) volume a 1 := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) [[a,1]] := continuousOn_inv₀.mono (by
      intro u hu
      rw [uIcc_of_le ha₁] at hu
      exact (ha₀.trans_le hu.1).ne')
    exact hc.intervalIntegrable.const_mul 3
  have h₁ : (∫ u in a..1, f u) ≤ ∫ u in a..1, 3*u⁻¹ := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha₁ hr hinv
    intro u hu
    have habs := ordinaryLaguerre_abs_sub_one_le k (ha₀.trans hu.1).le hu.2.le
    have hle := habs.trans (mul_le_mul_of_nonneg_left (min_le_right ((k : ℝ)*u) (1 : ℝ)) (by norm_num))
    dsimp [f]
    rw [abs_div, abs_of_pos (ha₀.trans hu.1), ← div_eq_mul_inv]
    simpa using div_le_div_of_nonneg_right hle (ha₀.trans hu.1).le
  change (∫ u in (0 : ℝ)..1, f u) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  refine (add_le_add h₀ h₁).trans_eq ?_
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha₀ zero_lt_one]
  simp only [sub_zero, smul_eq_mul, a, one_div, inv_inv]
  field_simp [hk₀.ne']

/-- Exact Lipschitz estimate printed for the single-step low-frequency
estimator, with the logarithmic dependence on the count. -/
theorem laguerreLowEstimator_succ_sub_abs_le
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    |laguerreLowEstimator L (k+1) - laguerreLowEstimator L k| ≤
      6*L*Real.log ((k : ℝ)+3) := by
  rw [laguerreLowEstimator_succ_sub, abs_mul, abs_div, abs_neg, abs_of_nonneg hL,
    abs_of_pos (by positivity : 0 < (k+1 : ℝ))]
  have hb (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      |∫ u in (0 : ℝ)..1, (ordinaryLaguerre j u - 1)/u| ≤ 3 * (1 + Real.log (k+1 : ℝ)) := by
    by_cases hj₀ : j = 0
    · subst j
      have hlog : 0 ≤ Real.log (k+1 : ℝ) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))
      simp [ordinaryLaguerre]
      linarith
    · refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        ((laguerreQuotient_intervalBound (Nat.pos_of_ne_zero hj₀)).trans ?_)
      have hlog : Real.log (j : ℝ) ≤ Real.log (k+1 : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hj₀)
          (by exact_mod_cast (Finset.mem_range.mp hj).le)
      linarith
  have hsum := (Finset.abs_sum_le_sum_abs
      (fun j => ∫ u in (0 : ℝ)..1, (ordinaryLaguerre j u - 1)/u) (Finset.range (k+1))).trans
    (Finset.sum_le_sum hb)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hlog : 1 + Real.log (k+1 : ℝ) ≤ 2 * Real.log ((k : ℝ)+3) := by
    have hp : 0 < Real.exp 1 * (k+1 : ℝ) := by positivity
    have h : Real.exp 1 * (k+1 : ℝ) ≤ ((k : ℝ)+3)^2 := by
      have h' := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
        (show 0 ≤ (k+1 : ℝ) by positivity)
      nlinarith only [h', sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    have h' := Real.log_le_log hp h
    rwa [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow, Nat.cast_two] at h'
  calc
    _ ≤ (L / (k+1 : ℝ)) * ((k+1 : ℝ) * (3*(1+Real.log (k+1 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3*L*(1+Real.log (k+1 : ℝ)) := by field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*L by positivity)
      linarith

private theorem laguerreLowEstimator_sub_abs_le
    {L : ℝ} (hL : 0 ≤ L) {j k : ℕ} (hjk : j ≤ k) :
    |laguerreLowEstimator L k - laguerreLowEstimator L j| ≤
      6*L*((k : ℝ)-j)*Real.log ((k : ℝ)+3) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hlog : Real.log ((k : ℝ)+3) ≤ Real.log ((↑(k+1) : ℝ)+3) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hk : 0 ≤ (k : ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hjk)
    calc
      _ ≤ |laguerreLowEstimator L (k+1) - laguerreLowEstimator L k| +
          |laguerreLowEstimator L k - laguerreLowEstimator L j| := abs_sub_le _ _ _
      _ ≤ 6*L*Real.log ((k : ℝ)+3) + 6*L*((k : ℝ)-j)*Real.log ((k : ℝ)+3) :=
        add_le_add (laguerreLowEstimator_succ_sub_abs_le hL k) ih
      _ ≤ 6*L*Real.log ((↑(k+1) : ℝ)+3) +
          6*L*((k : ℝ)-j)*Real.log ((↑(k+1) : ℝ)+3) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity))
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by push_cast; ring

private theorem log_tangent_le {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ Real.log a + (x-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  rw [sub_div, div_self ha.ne']
  linarith

/-- A pointwise second/fourth moment envelope centered at the integer part
of the Poisson mean. The latter has distance at most one from the true mean. -/
theorem laguerreLowEstimator_centered_square_le
    {L rate : ℝ} (hL : 0 ≤ L) (hRate : 0 ≤ rate) (n : ℕ) :
    (laguerreLowEstimator L n - laguerreLowEstimator L ⌊rate⌋₊)^2 ≤
      144 * L^2 * (((n : ℝ)-rate)^2 + rate) *
        (Real.log (rate+3)^2 + ((n : ℝ)-rate)^2/(rate+3)^2) := by
  let j := ⌊rate⌋₊
  let r := |(n : ℝ)-rate|
  let δ := rate-(j : ℝ)
  have hj : (j : ℝ) ≤ rate := Nat.floor_le hRate
  have hd₀ : 0 ≤ δ := sub_nonneg.mpr hj
  have hd₁ : δ ≤ 1 := by have h := Nat.lt_floor_add_one rate; change rate < (j : ℝ)+1 at h; dsimp [δ]; linarith
  have hdrate : δ ≤ rate := by dsimp [δ]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hδsq : δ^2 ≤ rate := (show δ^2 ≤ δ by nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr hd₁)]).trans hdrate
  have hr₀ : 0 ≤ r := abs_nonneg _
  have hdist : |(n : ℝ)-j| ≤ r+δ := by
    rw [show (n : ℝ)-j = ((n : ℝ)-rate)+δ by dsimp [δ]; ring]
    exact (abs_add_le _ _).trans_eq (congrArg (fun x => r+x) (abs_of_nonneg hd₀))
  have hmax : Real.log (((max n j : ℕ) : ℝ)+3) ≤ Real.log (rate+3) + r/(rate+3) := by
    have hnm : ((max n j : ℕ) : ℝ) ≤ rate+r := by
      rw [Nat.cast_max]
      exact max_le (by dsimp [r]; linarith [le_abs_self ((n : ℝ)-rate)])
        (hj.trans (le_add_of_nonneg_right hr₀))
    refine (log_tangent_le (x := ((max n j : ℕ) : ℝ)+3) (a := rate+3)
      (by positivity) (by positivity)).trans ?_
    exact add_le_add_right
      (div_le_div_of_nonneg_right (by linarith [hnm]) (by positivity)) _
  have hdiff : |laguerreLowEstimator L n - laguerreLowEstimator L j| ≤
      6*L*|(n : ℝ)-j| * Real.log (((max n j : ℕ) : ℝ)+3) := by
    rcases le_total j n with h | h
    · rw [max_eq_left h, abs_of_nonneg (show 0 ≤ (n : ℝ)-j from sub_nonneg.mpr (by exact_mod_cast h))]
      exact laguerreLowEstimator_sub_abs_le hL h
    · rw [max_eq_right h, abs_sub_comm (laguerreLowEstimator L n),
        abs_sub_comm (n : ℝ), abs_of_nonneg (show 0 ≤ (j : ℝ)-n from sub_nonneg.mpr (by exact_mod_cast h))]
      exact laguerreLowEstimator_sub_abs_le hL h
  have hlog₀ : 0 ≤ Real.log (((max n j : ℕ) : ℝ)+3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (max n j)])
  have hdiff' := hdiff.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdist (by positivity))
    hmax hlog₀ (by positivity : 0 ≤ 6*L*(r+δ)))
  have hrSq : (r+δ)^2 ≤ 2*(r^2+rate) := by nlinarith [sq_nonneg (r-δ)]
  have hlogSq : (Real.log (rate+3)+r/(rate+3))^2 ≤
      2*(Real.log (rate+3)^2+r^2/(rate+3)^2) := by
    rw [← div_pow]
    nlinarith [sq_nonneg (Real.log (rate+3)-r/(rate+3))]
  change (laguerreLowEstimator L n - laguerreLowEstimator L j)^2 ≤ _
  calc
    _ = |laguerreLowEstimator L n - laguerreLowEstimator L j|^2 := (sq_abs _).symm
    _ ≤ (6*L*(r+δ)*(Real.log (rate+3)+r/(rate+3)))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff' _
    _ = 36*L^2*(r+δ)^2*(Real.log (rate+3)+r/(rate+3))^2 := by ring
    _ ≤ 36*L^2*(2*(r^2+rate))*(2*(Real.log (rate+3)^2+r^2/(rate+3)^2)) := by
      gcongr
    _ = _ := by simp only [r, sq_abs]; ring

open ProbabilityTheory in
private theorem poisson_central_moment_two (rate : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ)-(rate : ℝ))^2) (poissonMeasure rate) ∧
      (∫ n : ℕ, ((n : ℝ)-(rate : ℝ))^2 ∂poissonMeasure rate) = (rate : ℝ) := by
  have h := poisson_hasSum_variance rate.coe_nonneg
  simp only [poisson_formula] at h
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h.summable
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using h.tsum_eq

open ProbabilityTheory in
private theorem poisson_central_moment_four (rate : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ)-(rate : ℝ))^4) (poissonMeasure rate) ∧
      (∫ n : ℕ, ((n : ℝ)-(rate : ℝ))^4 ∂poissonMeasure rate) = (rate : ℝ)+3*(rate : ℝ)^2 := by
  have h := poisson_hasSum_fourthCentral rate.coe_nonneg
  simp only [poisson_formula] at h
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_of_nonneg (Even.pow_nonneg (by decide : Even 4) _)] using h.summable
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using h.tsum_eq

open ProbabilityTheory in
/-- The low-frequency variance on the actual Poisson law. Bounding the
mean-square error about the count at the integer part of the mean uses only
the exact second and fourth central moments. -/
private theorem laguerreLowEstimator_poisson
    {L : ℝ} (hL : 0 ≤ L) (rate : ℝ≥0) :
    MemLp (laguerreLowEstimator L) 2 (poissonMeasure rate) ∧
    variance (laguerreLowEstimator L) (poissonMeasure rate) ≤
      144 * L^2 * (rate : ℝ) * (2 * Real.log ((rate : ℝ)+3)^2 + 4) := by
  let μ := poissonMeasure rate
  let x : ℝ := rate
  let r (n : ℕ) := (n : ℝ)-x
  let c := laguerreLowEstimator L ⌊x⌋₊
  let f (n : ℕ) := laguerreLowEstimator L n-c
  let a : ℝ := Real.log (x+3)^2
  let b : ℝ := ((x+3)^2)⁻¹
  let M (n : ℕ) := 144*L^2*(a*r n^2 + a*x + b*r n^4 + b*x*r n^2)
  have hx : 0 ≤ x := rate.coe_nonneg
  have hM (n : ℕ) : f n ^ 2 ≤ M n := by
    have h := laguerreLowEstimator_centered_square_le hL hx n
    change f n^2 ≤ 144*L^2*(r n^2+x)*(a+(r n)^2/(x+3)^2) at h
    convert h using 1
    dsimp [M, b]
    ring
  have h₂ : Integrable (fun n => r n^2) μ := (poisson_central_moment_two rate).1
  have h₄ : Integrable (fun n => r n^4) μ := (poisson_central_moment_four rate).1
  have hm₂ : (∫ n, r n^2 ∂μ) = x := (poisson_central_moment_two rate).2
  have hm₄ : (∫ n, r n^4 ∂μ) = x+3*x^2 := (poisson_central_moment_four rate).2
  have hi : Integrable M μ :=
    ((((h₂.const_mul a).add (integrable_const (a*x))).add (h₄.const_mul b)).add
      (h₂.const_mul (b*x))).const_mul (144*L^2)
  have hf : Integrable (fun n => f n^2) μ :=
    hi.mono' (.of_discrete) (Filter.Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hM n)
  have hm : (∫ n, M n ∂μ) = 144*L^2*(a*x+a*x+b*(x+3*x^2)+b*x*x) := by
    have he₁ := integral_add (h₂.const_mul a) (integrable_const (a*x))
    have he₂ := integral_add ((h₂.const_mul a).add (integrable_const (a*x))) (h₄.const_mul b)
    have he₃ := integral_add (((h₂.const_mul a).add (integrable_const (a*x))).add
      (h₄.const_mul b)) (h₂.const_mul (b*x))
    simp only [Pi.add_apply] at he₁ he₂ he₃
    simp only [M, integral_const_mul, he₃, he₂, he₁, integral_const, probReal_univ, one_smul, hm₂, hm₄]
  have hLp : MemLp (laguerreLowEstimator L) 2 μ := by
    have hs := (memLp_two_iff_integrable_sq (f := f) (.of_discrete)).mpr hf
    have hfun : laguerreLowEstimator L = f + fun _ => c := by
      funext n
      change laguerreLowEstimator L n = laguerreLowEstimator L n-c+c
      ring
    rw [hfun]
    exact hs.add (memLp_const c)
  refine ⟨hLp, ?_⟩
  have hvar : variance (laguerreLowEstimator L) μ = variance f μ := by
    change _ = variance (fun n => laguerreLowEstimator L n - c) μ
    exact (variance_sub_const (μ := μ) (X := laguerreLowEstimator L) (.of_discrete) c).symm
  rw [hvar]
  calc
    _ ≤ ∫ n, f n ^ 2 ∂μ := variance_le_expectation_sq (.of_discrete)
    _ ≤ ∫ n, M n ∂μ := integral_mono hf hi hM
    _ = _ := hm
    _ ≤ _ := by
      change 144*L^2*(a*x+a*x+b*(x+3*x^2)+b*x*x) ≤ 144*L^2*x*(2*a+4)
      have hb : b*(1+4*x) ≤ 4 := by
        dsimp [b]
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg x]
      have hbx := mul_le_mul_of_nonneg_left hb hx
      calc
        _ ≤ 144*L^2*(x*(2*a+4)) := mul_le_mul_of_nonneg_left (by nlinarith only [hbx]) (by positivity)
        _ = _ := by ring

/-- The high-frequency component `U(k)` of the estimator. -/
noncomputable def laguerreHighEstimator {J : Type*} (terms : Finset J)
    (L q : ℝ) (b t : J → ℝ) (k : ℕ) : ℝ :=
  (∫ u in L⁻¹..q, ordinaryLaguerre k (L*u)/u^2) +
    ∑ j ∈ terms, b j * ordinaryLaguerre k (L*t j)

/-- The affine component `A(k)` of the estimator. -/
noncomputable def laguerreAffineEstimator (L c : ℝ) (k : ℕ) : ℝ :=
  -L + L*(k : ℝ)*(Real.log L-c)

/-- The single-symbol estimator, with the exact integral, renormalization,
and finite Bessel expansion from the paper. -/
noncomputable def laguerreEntropyEstimator {J : Type*} (terms : Finset J)
    (L q c : ℝ) (b t : J → ℝ) (k : ℕ) : ℝ :=
  (∫ u in (0 : ℝ)..q, (ordinaryLaguerre k (L*u)-1+L*(k : ℝ)*u)/u^2) -
    1/q + L*(k : ℝ)*(Real.log (1/q)-c) +
    ∑ j ∈ terms, b j * ordinaryLaguerre k (L*t j)

private theorem ordinaryLaguerre_continuous (k : ℕ) : Continuous (ordinaryLaguerre k) := by
  unfold ordinaryLaguerre
  apply continuous_finsetSum _ fun j _ => by fun_prop

private theorem continuousOn_inv_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => x⁻¹) [[a,b]] := continuousOn_inv₀.mono (by
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (ha.trans_le hx.1).ne')

private theorem intervalIntegrable_inv_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
  (continuousOn_inv_interval ha hab).intervalIntegrable

private theorem intervalIntegrable_inv_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (x^2)⁻¹) volume a b := by
  have h : ContinuousOn (fun x : ℝ => x⁻¹^2) [[a,b]] := (continuousOn_inv_interval ha hab).pow 2
  simpa only [inv_pow] using h.intervalIntegrable

private theorem integral_inv_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x^2)⁻¹) = a⁻¹-b⁻¹ := by
  have hn : (0 : ℝ) ∉ [[a,b]] := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have h := integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by norm_num, hn⟩)
  norm_num [zpow_neg] at h
  rw [h]
  ring

/-- The exact decomposition used in the estimator variance bound. -/
theorem laguerreEntropyEstimator_split {J : Type*} (terms : Finset J) (b t : J → ℝ)
    {L q c : ℝ} (hL : 0 < L) (hcut : L⁻¹ ≤ q) (k : ℕ) :
    laguerreEntropyEstimator terms L q c b t k =
      laguerreLowEstimator L k + laguerreHighEstimator terms L q b t k +
        laguerreAffineEstimator L c k := by
  let a := L⁻¹
  let F (u : ℝ) := (ordinaryLaguerre k (L*u)-1+L*(k : ℝ)*u)/u^2
  let D (u : ℝ) := (ordinaryLaguerre k u - 1 + (k : ℝ)*u)/u^2
  let U (u : ℝ) := ordinaryLaguerre k (L*u)/u^2
  have ha : 0 < a := inv_pos.mpr hL
  have hq : 0 < q := ha.trans_le hcut
  have hLa : L*a = 1 := mul_inv_cancel₀ hL.ne'
  have he (u : ℝ) : F u = L^2 * D (L*u) := by
    by_cases hu : u = 0
    · simp [F,D,hu]
    · dsimp [F,D]
      field_simp [hL.ne', hu]
  have hlo : IntervalIntegrable F volume 0 a := by
    have h := (laguerreLowKernel_intervalIntegrable k le_rfl zero_le_one).comp_mul_left (c := L)
    rw [zero_div, one_div] at h
    exact (h.const_mul (L^2)).congr (fun u _ => (he u).symm)
  have hpow : IntervalIntegrable (fun u : ℝ => (u^2)⁻¹) volume a q :=
    intervalIntegrable_inv_sq_pos ha hcut
  have hU : IntervalIntegrable U volume a q := by
    have hc : Continuous (fun u => ordinaryLaguerre k (L*u)) :=
      (ordinaryLaguerre_continuous k).comp (continuous_const.mul continuous_id)
    simpa only [U, div_eq_mul_inv, mul_comm] using hpow.continuousOn_mul hc.continuousOn
  have hlin (u : ℝ) : F u = (U u - (u^2)⁻¹) + (L*(k : ℝ))*u⁻¹ := by
    by_cases hu : u = 0
    · simp [F,U,hu]
    · dsimp [F,U]
      field_simp [hu]
  have hlinInt : IntervalIntegrable (fun u : ℝ => (L*(k : ℝ))*u⁻¹) volume a q :=
    (intervalIntegrable_inv_pos ha hcut).const_mul _
  have hhi : IntervalIntegrable F volume a q :=
    ((hU.sub hpow).add hlinInt).congr (fun u _ => (hlin u).symm)
  have hlow : (∫ u in (0 : ℝ)..a, F u) = laguerreLowEstimator L k := by
    simp only [he, intervalIntegral.integral_const_mul, laguerreLowEstimator]
    rw [pow_two, mul_assoc, intervalIntegral.mul_integral_comp_mul_left, mul_zero, hLa]
  have hhigh : (∫ u in a..q, F u) = (∫ u in a..q, U u) -
      (L-q⁻¹) + L*(k : ℝ)*Real.log (q*L) := by
    simp_rw [hlin]
    rw [intervalIntegral.integral_add (hU.sub hpow) hlinInt,
      intervalIntegral.integral_sub hU hpow, intervalIntegral.integral_const_mul,
      integral_inv_sq_pos ha hcut, integral_inv_of_pos ha hq]
    simp [a, div_eq_mul_inv]
  unfold laguerreEntropyEstimator
  change (∫ u in (0 : ℝ)..q, F u) - 1/q + L*(k : ℝ)*(Real.log (1/q)-c) + _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hlo hhi, hlow, hhigh]
  simp only [laguerreHighEstimator, laguerreAffineEstimator, U, one_div, Real.log_inv,
    Real.log_mul hq.ne' hL.ne']
  ring

/-- Exact uniform bound for the high-frequency term under Szegő's inequality. -/
theorem laguerreHighEstimator_abs_le {J : Type*} (terms : Finset J) (b t : J → ℝ)
    {L q : ℝ} (hL : 0 < L) (hcut : L⁻¹ ≤ q)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q) (k : ℕ) :
    |laguerreHighEstimator terms L q b t k| ≤
      (L+∑ j ∈ terms, |b j|) * Real.exp (L*q/2) := by
  let a := L⁻¹
  let M := Real.exp (L*q/2)
  have ha : 0 < a := inv_pos.mpr hL
  have hb (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ q) : |ordinaryLaguerre k (L*u)| ≤ M :=
    (ordinaryLaguerre_abs_le_exp k (mul_nonneg hL.le hu₀)).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hL.le) (by norm_num)))
  have hi : IntervalIntegrable (fun u : ℝ => (u^2)⁻¹) volume a q :=
    intervalIntegrable_inv_sq_pos ha hcut
  have hf : IntervalIntegrable (fun u : ℝ => ordinaryLaguerre k (L*u)/u^2) volume a q := by
    have hc : Continuous (fun u => ordinaryLaguerre k (L*u)) :=
      (ordinaryLaguerre_continuous k).comp (continuous_const.mul continuous_id)
    simpa only [div_eq_mul_inv, mul_comm] using hi.continuousOn_mul hc.continuousOn
  have hA :
      |∫ u in a..q, ordinaryLaguerre k (L*u)/u^2| ≤ L*M := by
    refine (intervalIntegral.abs_integral_le_integral_abs hcut).trans ?_
    calc
      _ ≤ ∫ u in a..q, M * (u^2)⁻¹ :=
        intervalIntegral.integral_mono_on hcut hf.abs (hi.const_mul M) (by
          intro u hu
          rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u^2)⁻¹)]
          exact mul_le_mul_of_nonneg_right (hb u (ha.trans_le hu.1).le hu.2) (by positivity))
      _ = M * (a⁻¹-q⁻¹) := by rw [intervalIntegral.integral_const_mul, integral_inv_sq_pos ha hcut]
      _ ≤ _ := by
        dsimp [a]
        rw [inv_inv, mul_comm L]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (ha.trans_le hcut).le))
          (Real.exp_pos _).le
  have hB : |∑ j ∈ terms, b j * ordinaryLaguerre k (L*t j)| ≤
      (∑ j ∈ terms, |b j|)*M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb (t j) (hfreq j hj).1 (hfreq j hj).2) (abs_nonneg _)
  exact (abs_add_le _ _).trans (by simpa only [add_mul] using add_le_add hA hB)

open ProbabilityTheory in
/-- The mean of the actual Poisson count is its rate. -/
theorem poissonCount_mean (rate : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure rate) = (rate : ℝ) := by
  have hm := poisson_hasSum_mean rate.coe_nonneg
  rw [integral_poissonMeasure]
  simpa only [poisson_formula, smul_eq_mul] using hm.tsum_eq

open ProbabilityTheory in
/-- The actual Poisson count has a finite second moment and variance equal to its rate. -/
theorem poisson_count_memLp_and_variance (rate : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure rate) ∧
      variance (fun n : ℕ => (n : ℝ)) (poissonMeasure rate) = (rate : ℝ) := by
  have hs := poisson_hasSum_second rate.coe_nonneg
  simp only [poisson_formula] at hs
  refine ⟨(memLp_two_iff_integrable_sq (.of_discrete)).2 ?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs.summable
  · rw [variance_eq_integral (by exact .of_discrete), poissonCount_mean]
    exact (poisson_central_moment_two rate).2

open ProbabilityTheory in
/-- Exact affine-estimator variance on the actual Poisson law. -/
theorem laguerreAffineEstimator_poisson (L c : ℝ) (rate : ℝ≥0) :
    MemLp (laguerreAffineEstimator L c) 2 (poissonMeasure rate) ∧
      variance (laguerreAffineEstimator L c) (poissonMeasure rate) =
        L^2*(Real.log L-c)^2*(rate : ℝ) := by
  let a := L*(Real.log L-c)
  obtain ⟨hmem,hvar⟩ := poisson_count_memLp_and_variance rate
  have he : laguerreAffineEstimator L c = fun k : ℕ => -L + a*(k : ℝ) := by
    funext k
    unfold laguerreAffineEstimator
    dsimp [a]
    ring
  rw [he]
  refine ⟨(memLp_const (-L)).add (hmem.const_mul a), ?_⟩
  rw [variance_const_add (.of_discrete), variance_const_mul, hvar]
  dsimp [a]
  ring

open ProbabilityTheory in
private theorem variance_add_three_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    variance (fun ω => f ω+g ω+h ω) μ ≤ 3*(variance f μ+variance g μ+variance h μ) := by
  let F ω := f ω - ∫ w, f w ∂μ
  let G ω := g ω - ∫ w, g w ∂μ
  let H ω := h ω - ∫ w, h w ∂μ
  have hF : MemLp F 2 μ := hf.sub (memLp_const _)
  have hG : MemLp G 2 μ := hg.sub (memLp_const _)
  have hH : MemLp H 2 μ := hh.sub (memLp_const _)
  have hFgH : MemLp (fun ω => F ω+G ω+H ω) 2 μ := (hF.add hG).add hH
  have hmean :
      (∫ ω, f ω+g ω+h ω ∂μ) = (∫ ω, f ω ∂μ)+(∫ ω, g ω ∂μ)+(∫ ω, h ω ∂μ) := by
    have hiF := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hiG := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hiH := hh.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have he₁ := integral_add hiF hiG
    have he₂ := integral_add (hiF.add hiG) hiH
    simp only [Pi.add_apply] at he₂
    exact he₂.trans (congrArg (fun x => x+∫ ω, h ω ∂μ) he₁)
  have hfgh : AEMeasurable (fun ω => f ω+g ω+h ω) μ :=
    ((hf.add hg).add hh).aemeasurable
  rw [variance_eq_integral hfgh, hmean, variance_eq_integral hf.aemeasurable,
    variance_eq_integral hg.aemeasurable, variance_eq_integral hh.aemeasurable]
  have he (ω : Ω) : f ω+g ω+h ω -
      ((∫ w, f w ∂μ)+(∫ w, g w ∂μ)+(∫ w, h w ∂μ)) = F ω+G ω+H ω := by
    dsimp [F,G,H]
    ring
  simp_rw [he]
  change (∫ ω, (F ω+G ω+H ω)^2 ∂μ) ≤
    3*((∫ ω, F ω^2 ∂μ)+(∫ ω, G ω^2 ∂μ)+(∫ ω, H ω^2 ∂μ))
  have hFG := integral_add hF.integrable_sq hG.integrable_sq
  have hFGH := integral_add (hF.integrable_sq.add hG.integrable_sq) hH.integrable_sq
  simp only [Pi.add_apply] at hFGH
  rw [← hFG, ← hFGH, ← integral_const_mul]
  exact integral_mono hFgH.integrable_sq
    (((hF.integrable_sq.add hG.integrable_sq).add hH.integrable_sq).const_mul 3)
    (fun ω => by nlinarith only [sq_nonneg (F ω-G ω), sq_nonneg (F ω-H ω), sq_nonneg (G ω-H ω)])

open ProbabilityTheory in
private theorem laguerreHighEstimator_poisson {J : Type*} (terms : Finset J) (b t : J → ℝ)
    {L q : ℝ} (hL : 0 < L) (hcut : L⁻¹ ≤ q)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q) (r : ℝ≥0) :
    MemLp (laguerreHighEstimator terms L q b t) 2 (poissonMeasure r) ∧
      variance (laguerreHighEstimator terms L q b t) (poissonMeasure r) ≤
        (L+∑ j ∈ terms, |b j|)^2 * Real.exp (L*q) := by
  let K := (L+∑ j ∈ terms, |b j|) * Real.exp (L*q/2)
  have hb k := laguerreHighEstimator_abs_le terms b t hL hcut hfreq k
  have hm : MemLp (laguerreHighEstimator terms L q b t) 2 (poissonMeasure r) :=
    MemLp.of_bound (.of_discrete) K (Filter.Eventually.of_forall hb)
  refine ⟨hm, (variance_le_expectation_sq (.of_discrete)).trans ?_⟩
  calc
    _ ≤ ∫ _ : ℕ, K^2 ∂poissonMeasure r :=
      integral_mono hm.integrable_sq (integrable_const _) (fun k => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2)
    _ = _ := by
      rw [integral_const, probReal_univ, one_smul]
      dsimp [K]
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

open ProbabilityTheory in
/-- Single-symbol variance estimate for the actual estimator. Its terms retain
the separate frequency and Poisson intensity factors from the variance proof. -/
theorem laguerreEntropyEstimator_poisson_variance {J : Type*} (terms : Finset J) (b t : J → ℝ)
    {L q c : ℝ} (hL : 0 < L) (hcut : L⁻¹ ≤ q)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q) (r : ℝ≥0) :
    variance (laguerreEntropyEstimator terms L q c b t) (poissonMeasure r) ≤
      3*(144*L^2*(r : ℝ)*(2*Real.log ((r : ℝ)+3)^2+4) +
        (L+∑ j ∈ terms, |b j|)^2 * Real.exp (L*q) +
        L^2*(Real.log L-c)^2*(r : ℝ)) := by
  obtain ⟨hD, vD⟩ := laguerreLowEstimator_poisson hL.le r
  obtain ⟨hU, vU⟩ := laguerreHighEstimator_poisson terms b t hL hcut hfreq r
  obtain ⟨hA, vA⟩ := laguerreAffineEstimator_poisson L c r
  have he : laguerreEntropyEstimator terms L q c b t = fun k =>
      laguerreLowEstimator L k + laguerreHighEstimator terms L q b t k +
        laguerreAffineEstimator L c k := funext (laguerreEntropyEstimator_split terms b t hL hcut)
  rw [he]
  exact (variance_add_three_le hD hU hA).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add vD vU) vA.le) (by norm_num))

open ProbabilityTheory in
/-- The actual Laguerre entropy estimator has a square-integrable Poisson
output under the cutoff hypotheses of the variance estimate. -/
theorem laguerreEntropyEstimator_memLp_poisson {J : Type*} (terms : Finset J) (b t : J → ℝ)
    {L q c : ℝ} (hL : 0 < L) (hcut : L⁻¹ ≤ q)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q) (r : ℝ≥0) :
    MemLp (laguerreEntropyEstimator terms L q c b t) 2 (poissonMeasure r) := by
  obtain ⟨hD, -⟩ := laguerreLowEstimator_poisson hL.le r
  obtain ⟨hU, -⟩ := laguerreHighEstimator_poisson terms b t hL hcut hfreq r
  obtain ⟨hA, -⟩ := laguerreAffineEstimator_poisson L c r
  have he : laguerreEntropyEstimator terms L q c b t = fun k =>
      laguerreLowEstimator L k + laguerreHighEstimator terms L q b t k +
        laguerreAffineEstimator L c k := funext (laguerreEntropyEstimator_split terms b t hL hcut)
  rw [he]
  exact (hD.add hU).add hA

open ProbabilityTheory in
/-- The bound of Lemma 5 with an explicit uniform constant and the actual
Poisson count law. The vector of weights represents the printed simplex
using nonnegative coordinates summing to one. -/
theorem laguerreEntropyEstimator_normalized_variance {J : Type*} (terms : Finset J)
    (b t : J → ℝ)
    {S : ℕ} {m : ℝ≥0} {q c : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hS : Real.exp (1/q) ≤ (S : ℝ)) (hm : (m : ℝ) ≤ (S : ℝ)^2)
    (P : Fin S → ℝ≥0) (hP : ∑ i, P i = 1)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q) :
    let L := Real.log (S : ℝ)
    let C := 3 * (3168 + (1+∑ j ∈ terms, |b j|)^2 + (1+|c|)^2)
    (∑ i : Fin S, variance (laguerreEntropyEstimator terms L q c b t) (poissonMeasure (m*P i))) /
      (S : ℝ)^2 ≤ C * (L^2 * (S : ℝ)^(q-1) + (m : ℝ)*L^4/(S : ℝ)^2) := by
  intro L C
  let B := ∑ j ∈ terms, |b j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hS₀ : 0 < (S : ℝ) := (Real.exp_pos _).trans_le hS
  have hL : 1/q ≤ L := (Real.le_log_iff_exp_le hS₀).mpr hS
  have hL₁ : 1 ≤ L := (one_le_div hq₀).mpr hq₁.le |>.trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hcut : L⁻¹ ≤ q := by
    simpa only [div_eq_mul_inv, one_mul, inv_inv] using (inv_le_inv₀ hL₀ (by positivity : 0 < 1/q)).2 hL
  have hS₂ : 2 ≤ (S : ℝ) := Real.exp_one_gt_two.le.trans
    ((Real.exp_le_exp.mpr ((one_le_div hq₀).mpr hq₁.le)).trans hS)
  have hPi (i : Fin S) : P i ≤ 1 := by
    rw [← hP]
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
  have hlog (i : Fin S) : Real.log ((m*P i : ℝ≥0)+3 : ℝ) ≤ 3*L := by
    have hrate : ((m*P i : ℝ≥0) : ℝ) ≤ (S : ℝ)^2 :=
      (mul_le_of_le_one_right m.coe_nonneg (by exact_mod_cast hPi i)).trans hm
    have hc : ((m*P i : ℝ≥0) : ℝ)+3 ≤ (S : ℝ)^3 := by
      calc
        _ ≤ (S : ℝ)^2+3 := add_le_add_left hrate _
        _ ≤ (S : ℝ)^2+(S : ℝ)^2 := by nlinarith
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (S : ℝ)) (sub_nonneg.mpr hS₂)]
    have hh := Real.log_le_log (by positivity) hc
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using hh
  have haff : (Real.log L-c)^2 ≤ (1+|c|)^2*L^2 := by
    have hlog₀ : 0 ≤ Real.log L := Real.log_nonneg hL₁
    have hlog₁ : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL₀]
    have habs : |Real.log L-c| ≤ (1+|c|)*L := by
      have h := abs_sub (Real.log L) c
      rw [abs_of_nonneg hlog₀] at h
      have hc := mul_le_mul_of_nonneg_left hL₁ (abs_nonneg c)
      nlinarith only [h, hlog₁, hc]
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hhigh : (L+B)^2 ≤ (1+B)^2*L^2 := by
    have h : L+B ≤ (1+B)*L := by nlinarith [mul_le_mul_of_nonneg_left hL₁ hB]
    simpa only [mul_pow] using pow_le_pow_left₀ (add_nonneg hL₀.le hB) h 2
  have hpoint (i : Fin S) :
      variance (laguerreEntropyEstimator terms L q c b t) (poissonMeasure (m*P i)) ≤
        3*((3168+(1+|c|)^2)*L^4*((m*P i : ℝ≥0) : ℝ) +
          (1+B)^2*L^2*Real.exp (L*q)) := by
    let r : ℝ := (m*P i : ℝ≥0)
    have hr : 0 ≤ r := NNReal.coe_nonneg _
    have hls : Real.log (r+3)^2 ≤ (3*L)^2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (hlog i) 2
    have hlow : 144 * L^2 * r * (2*Real.log (r+3)^2+4) ≤ 3168 * L^4 * r := by
      have hL₂ : 1 ≤ L^2 := by nlinarith
      have h : 2*Real.log (r+3)^2+4 ≤ 22*L^2 := by nlinarith only [hls,hL₂]
      calc
        _ ≤ 144*L^2*r*(22*L^2) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    refine (laguerreEntropyEstimator_poisson_variance terms b t hL₀ hcut hfreq (m*P i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change 144*L^2*r*(2*Real.log (r+3)^2+4) + (L+B)^2*Real.exp (L*q) +
      L^2*(Real.log L-c)^2*r ≤ _
    have hh := mul_le_mul_of_nonneg_right hhigh (Real.exp_nonneg (L*q))
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haff (sq_nonneg L)) hr
    nlinarith only [hlow, hh, ha]
  have hmass : (∑ i, ((m*P i : ℝ≥0) : ℝ)) = (m : ℝ) := by
    rw [← NNReal.coe_sum, ← Finset.mul_sum, hP, mul_one]
  have hexp : Real.exp (L*q) = (S : ℝ)^q := by
    rw [Real.rpow_def_of_pos hS₀, mul_comm]
  have hsums := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hmass] at hsums
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp] at hsums
  have hscale : (S : ℝ)^(q-1) = (S : ℝ)^q / S := by
    rw [Real.rpow_sub hS₀, Real.rpow_one]
  refine (div_le_div_of_nonneg_right hsums (by positivity)).trans ?_
  let A := 3168 + (1+|c|)^2
  let E := (1+B)^2
  let x := L^2*(S : ℝ)^(q-1)
  let y := (m : ℝ)*L^4/(S : ℝ)^2
  change (3*(A*L^4*(m : ℝ)+(S : ℝ)*(E*L^2*(S : ℝ)^q)))/(S : ℝ)^2 ≤
    3*(3168+E+(1+|c|)^2)*(x+y)
  have he : (3*(A*L^4*(m : ℝ)+(S : ℝ)*(E*L^2*(S : ℝ)^q)))/(S : ℝ)^2 =
      3*(A*y+E*x) := by
    dsimp [x,y]
    rw [hscale]
    field_simp [hS₀.ne']
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [he]
  calc
    _ ≤ 3*((A+E)*y+(A+E)*x) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hy)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hx)) (by norm_num)
    _ = _ := by dsimp [A]; ring

run_cmd do
  for declaration in #[``poissonCount_mean, ``poisson_count_memLp_and_variance] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
