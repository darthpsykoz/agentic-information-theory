import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The Poisson clock tail in the fixed-size entropy upper bound. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem poissonClock_exp_integral (m : ℝ≥0) (θ : ℝ) :
    Integrable (fun k : ℕ => Real.exp (θ*(k : ℝ))) (poissonMeasure m) ∧
      mgf (fun k : ℕ => (k : ℝ)) (poissonMeasure m) θ = Real.exp ((m : ℝ)*(Real.exp θ-1)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((m : ℝ)*Real.exp θ)).mul_left (Real.exp (-(m : ℝ)))
  have hs (k : ℕ) : Real.exp (-(m : ℝ)) * (m : ℝ)^k / (k.factorial : ℝ) *
      Real.exp (θ*(k : ℝ)) =
      Real.exp (-(m : ℝ)) * (((m : ℝ)*Real.exp θ)^k / (k.factorial : ℝ)) := by
    rw [mul_comm θ, Real.exp_nat_mul, mul_pow]
    ring
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, hs]
    exact h.summable
  · unfold mgf
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    simp_rw [hs]
    rw [h.tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

/-- The exact Chernoff rate for overflow of the actual Poisson clock. -/
theorem entropyPoissonClock_chernoff (m : ℝ≥0) {n : ℕ} (hm : 0 < m)
    (hmn : (m : ℝ) ≤ (n : ℝ)) :
    (poissonMeasure m).real (Ioi n) ≤
      Real.exp (-((m : ℝ)*((n : ℝ)/(m : ℝ)*Real.log ((n : ℝ)/(m : ℝ)) -
        (n : ℝ)/(m : ℝ) + 1))) := by
  have hm0 : 0 < (m : ℝ) := hm
  have hn0 : 0 < (n : ℝ) := hm0.trans_le hmn
  let θ := Real.log ((n : ℝ)/(m : ℝ))
  have hθ : 0 ≤ θ := Real.log_nonneg ((one_le_div hm0).mpr hmn)
  obtain ⟨hi, hM⟩ := poissonClock_exp_integral m θ
  have hsub : Ioi n ⊆ {k : ℕ | (n : ℝ) ≤ (k : ℝ)} :=
    fun k hk => by exact_mod_cast (show n < k from hk).le
  refine (measureReal_mono hsub).trans
    ((measure_ge_le_exp_mul_mgf (n : ℝ) hθ hi).trans_eq ?_)
  rw [hM, ← Real.exp_add]
  change Real.exp (-Real.log ((n : ℝ)/(m : ℝ))*(n : ℝ) +
      (m : ℝ)*(Real.exp (Real.log ((n : ℝ)/(m : ℝ)))-1)) = _
  rw [Real.exp_log (div_pos hn0 hm0)]
  congr 1
  field_simp [hm0.ne']
  ring

private theorem entropyClock_log_one_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Real.log (1-δ) ≤ -δ-δ^2/2 := by
  let f (x : ℝ) := -Real.log (1-x)-x-x^2/2
  have hf (x : ℝ) (hx : x ∈ Icc 0 δ) : HasDerivAt f ((1-x)⁻¹-1-x) x := by
    have hx1 : 0 < 1-x := by linarith [hx.2]
    have hs : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      change HasDerivAt (fun t : ℝ => 1-t) (0-1) x at h
      simpa only [zero_sub] using h
    have hlog := (hs.log hx1.ne').neg
    have hsq := ((hasDerivAt_id x).pow 2).div_const 2
    have h := (hlog.sub (hasDerivAt_id x)).sub hsq
    change HasDerivAt f (-(-1/(1-x))-1-(2*x^(2-1)*1)/2) x at h
    have heq : -(-1/(1-x))-1-(2*x^(2-1)*1)/2 = (1-x)⁻¹-1-x := by
      norm_num [div_eq_mul_inv]
      ring
    simpa only [heq] using h
  have hnonneg (x : ℝ) (hx : x ∈ Icc 0 δ) : 0 ≤ deriv f x := by
    rw [(hf x hx).deriv]
    have hx1 : 0 < 1-x := by linarith [hx.2]
    have hEq : (1-x)⁻¹-1-x = x^2/(1-x) := by
      field_simp [hx1.ne']
      ring
    rw [hEq]
    positivity
  have hmono : MonotoneOn f (Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => hnonneg x (interior_subset hx))
  have hp := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [f] at hp
  simp only [sub_zero, Real.log_one, neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hp
  linarith

/-- The explicit quadratic rate used when the clock mean is (n(1-delta)). -/
theorem entropyPoissonClock_quadratic_tail {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let m : ℝ≥0 := ⟨(n : ℝ)*(1-δ), mul_nonneg (Nat.cast_nonneg _) (by linarith)⟩
    (poissonMeasure m).real (Ioi n) ≤ Real.exp (-((n : ℝ)*δ^2/2)) := by
  intro m
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδp : 0 < 1-δ := by linarith
  have hm_eq : (m : ℝ) = (n : ℝ)*(1-δ) := rfl
  have hm : 0 < m := by
    change 0 < (n : ℝ)*(1-δ)
    exact mul_pos hn0 hδp
  have hmn : (m : ℝ) ≤ (n : ℝ) := by
    rw [hm_eq]
    exact mul_le_of_le_one_right hn0.le (by linarith)
  refine (entropyPoissonClock_chernoff m hm hmn).trans (Real.exp_le_exp.mpr ?_)
  have he : -((m : ℝ)*((n : ℝ)/(m : ℝ)*Real.log ((n : ℝ)/(m : ℝ)) -
      (n : ℝ)/(m : ℝ) + 1)) = (n : ℝ)*(Real.log (1-δ)+δ) := by
    rw [hm_eq, show (n : ℝ)/((n : ℝ)*(1-δ)) = 1/(1-δ) by field_simp [hn0.ne', hδp.ne'],
      Real.log_div one_ne_zero hδp.ne', Real.log_one, zero_sub]
    field_simp [hδp.ne']
    ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left (entropyClock_log_one_sub_le hδ0 hδ1) hn0.le]

private theorem paper_delta_lt_one {n : ℕ} (hn : 1 < n) :
    (n : ℝ)^(-(1/4 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by norm_num)

/-- The exact deliberately undershot sample count in the entropy upper bound. -/
noncomputable def entropyFixedSamplePoissonMean (n : ℕ) : ℝ≥0 :=
  ⟨(n : ℝ)*(1 - (n : ℝ)^(-(1/4 : ℝ))), by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by norm_num)))⟩

/-- The deliberately undershot clock has a positive mean once two samples are available. -/
theorem entropyFixedSamplePoissonMean_pos {n : ℕ} (hn : 1 < n) :
    0 < entropyFixedSamplePoissonMean n :=
  mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hn)) (sub_pos.mpr (paper_delta_lt_one hn))

/-- The deliberately undershot clock has mean at most the available sample size. -/
theorem entropyFixedSamplePoissonMean_le (n : ℕ) :
    (entropyFixedSamplePoissonMean n : ℝ) ≤ n :=
  mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The manuscript's overflow bound at mean `n (1 - n^(-1/4))`. -/
theorem entropyPoissonClock_paper_tail {n : ℕ} (hn : 1 < n) :
    (poissonMeasure (entropyFixedSamplePoissonMean n)).real (Ioi n) ≤
      Real.exp (-Real.sqrt (n : ℝ)/2) := by
  let δ := (n : ℝ)^(-(1/4 : ℝ))
  have hnN := zero_lt_one.trans hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hnN
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hn0.le _
  have hδ1 : δ < 1 := paper_delta_lt_one hn
  have h := entropyPoissonClock_quadratic_tail hnN hδ0 hδ1
  have hpow : (n : ℝ)*δ^2 = Real.sqrt (n : ℝ) := by
    change (n : ℝ)*((n : ℝ)^(-(1/4 : ℝ)))^2 = _
    calc
      _ = ((n : ℝ)^(1 : ℝ))*((n : ℝ)^((-(1/4 : ℝ))*2)) := by
        rw [Real.rpow_one, Real.rpow_mul hn0.le, show (2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]; norm_num
  change (poissonMeasure (entropyFixedSamplePoissonMean n)).real (Ioi n) ≤ _ at h
  rw [hpow] at h
  simpa only [neg_div] using h

/-- The normalized fixed-size overflow term vanishes in the paper's bias-dominated regime. -/
theorem entropyPoissonClock_normalized_overflow_tendsto {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0)) :
    Tendsto (fun i => ((n i : ℝ)*Real.log (S i)/S i)^2 * Real.log (S i)^2 *
      (poissonMeasure (entropyFixedSamplePoissonMean (n i))).real (Ioi (n i))) l (𝓝 0) := by
  have hns : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hroot : Tendsto (fun i => Real.sqrt (n i : ℝ)/2) l atTop :=
    (Real.tendsto_sqrt_atTop.comp hns).atTop_div_const (by norm_num)
  have hexp : Tendsto (fun i => (n i : ℝ)*Real.exp (-Real.sqrt (n i : ℝ)/2)) l (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hroot).const_mul 4
    rw [mul_zero] at h
    apply h.congr
    intro i
    change 4 * ((Real.sqrt (n i : ℝ)/2)^2 * Real.exp (-(Real.sqrt (n i : ℝ)/2))) = _
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (n i) : 0 ≤ (n i : ℝ))
    rw [← neg_div]
    linear_combination Real.exp (-Real.sqrt (n i : ℝ)/2) * hsq
  have hupper := hsmall.mul hexp
  rw [zero_mul] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall (fun i => by positivity)
  · filter_upwards [hn.eventually_gt_atTop 1] with i hi
    calc
      _ ≤ ((n i : ℝ)*Real.log (S i)/S i)^2 * Real.log (S i)^2 *
          Real.exp (-Real.sqrt (n i : ℝ)/2) :=
        mul_le_mul_of_nonneg_left (entropyPoissonClock_paper_tail hi) (by positivity)
      _ = _ := by simp only [div_pow]; ring

run_cmd do
  for declaration in #[``entropyPoissonClock_chernoff, ``entropyPoissonClock_quadratic_tail,
      ``entropyFixedSamplePoissonMean_pos, ``entropyFixedSamplePoissonMean_le,
      ``entropyPoissonClock_paper_tail, ``entropyPoissonClock_normalized_overflow_tendsto] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
