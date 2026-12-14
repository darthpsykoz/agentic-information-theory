import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerrePoisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! The low-frequency increment of the Laguerre entropy estimator. -/

open MeasureTheory Set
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
the low-frequency estimator. The large-argument case uses the cited bound. -/
theorem ordinaryLaguerre_abs_sub_one_le (hSzego : SzegoLaguerreBound) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    |ordinaryLaguerre k u - 1| ≤ 3 * min ((k : ℝ)*u) 1 := by
  by_cases hk : (k : ℝ)*u ≤ 1
  · rw [min_eq_left hk]
    exact ordinaryLaguerre_abs_sub_one_small k hu hk
  · rw [min_eq_right (le_of_not_ge hk)]
    have hp := ordinaryLaguerre_abs_le_exp hSzego k hu
    have he : Real.exp (1/2) < 2 := by
      have h : Real.exp (1/2)^2 = Real.exp 1 := by
        rw [pow_two, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos (1/2)]
    have hl := Real.exp_le_exp.mpr (show u/2 ≤ 1/2 by linarith)
    linarith [abs_sub (ordinaryLaguerre k u) (1 : ℝ), abs_one (α := ℝ)]

private theorem laguerreQuotient_intervalBound (hSzego : SzegoLaguerreBound) {k : ℕ}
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
    have habs := ordinaryLaguerre_abs_sub_one_le hSzego k hu.1.le (hu.2.le.trans ha₁)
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
    have habs := ordinaryLaguerre_abs_sub_one_le hSzego k (ha₀.trans hu.1).le hu.2.le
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
theorem laguerreLowEstimator_succ_sub_abs_le (hSzego : SzegoLaguerreBound)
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
        ((laguerreQuotient_intervalBound hSzego (Nat.pos_of_ne_zero hj₀)).trans ?_)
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

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
