import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreVariance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MomentNorm

/-! The Poisson expectation of the exact Laguerre entropy estimator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
  (poisson_formula poisson_hasSum_mean poisson_hasSum_second)

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem laguerre_bias_sub_one_le (k : ℕ) {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    |ordinaryLaguerre k u-1| ≤ (3+Real.exp (U/2)) * ((k : ℝ)*u) := by
  by_cases h : u ≤ 1
  · have hlo := (ordinaryLaguerre_abs_sub_one_le k hu h).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 3))
    exact hlo.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  · by_cases hk : k = 0
    · subst k
      simp [ordinaryLaguerre]
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hku : 1 ≤ (k : ℝ)*u := (le_of_not_ge h).trans (le_mul_of_one_le_left hu hk')
    calc
      _ ≤ |ordinaryLaguerre k u| + 1 := by simpa only [abs_one] using abs_sub _ (1 : ℝ)
      _ ≤ Real.exp (U/2) + 1 := add_le_add
        ((ordinaryLaguerre_abs_le_exp k hu).trans (Real.exp_le_exp.mpr (show u/2 ≤ U/2 by linarith))) le_rfl
      _ ≤ 3 + Real.exp (U/2) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hku

private theorem laguerre_bias_sub_tangent_le (k : ℕ) {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    |ordinaryLaguerre k u - 1 + (k : ℝ)*u| ≤
      (3+Real.exp (U/2)) * ((k : ℝ)^2 * u^2) := by
  let C := 3+Real.exp (U/2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hinc (n : ℕ) :
      |ordinaryLaguerre (n+1) u - ordinaryLaguerre n u + u| ≤ C*((n : ℝ)*u^2) := by
    have he : ordinaryLaguerre (n+1) u - ordinaryLaguerre n u + u =
        (-u/(n+1 : ℝ)) * ∑ j ∈ Finset.range (n+1), (ordinaryLaguerre j u - 1) := by
      rw [ordinaryLaguerre_succ_sub_eq_average, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one]
      field_simp
      ring
    have hsum : |∑ j ∈ Finset.range (n+1), (ordinaryLaguerre j u - 1)| ≤
        (n+1 : ℝ) * (C*((n : ℝ)*u)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), |ordinaryLaguerre j u - 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (n+1), C*((n : ℝ)*u) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : (j : ℝ) ≤ n := by
            exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          exact (laguerre_bias_sub_one_le j hu huU).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hu) hC)
        _ = _ := by simp [nsmul_eq_mul]
    rw [he, abs_mul, abs_div, abs_neg, abs_of_nonneg hu, abs_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ))]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    field_simp
  induction k with
  | zero => simp [ordinaryLaguerre]
  | succ k ih =>
    rw [show ordinaryLaguerre (k+1) u - 1 + ((k+1 : ℕ) : ℝ)*u =
        (ordinaryLaguerre k u - 1 + (k : ℝ)*u) +
          (ordinaryLaguerre (k+1) u - ordinaryLaguerre k u + u) by push_cast; ring]
    refine (abs_add_le _ _).trans ((add_le_add ih (hinc k)).trans ?_)
    change C*((k : ℝ)^2*u^2) + C*((k : ℝ)*u^2) ≤ C*(((k+1 : ℕ) : ℝ)^2*u^2)
    rw [← mul_add, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private noncomputable def poissonLaguerreBiasIntegrand (L : ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  (ordinaryLaguerre k (L*x)-1+L*(k : ℝ)*x)/x^2

private theorem poissonLaguerreBiasIntegrand_abs_le {L q x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioc 0 q) (k : ℕ) :
    |poissonLaguerreBiasIntegrand L x k| ≤
      (3+Real.exp (L*q/2)) * L^2 * (k : ℝ)^2 := by
  have hu : 0 ≤ L*x := mul_nonneg hL.le hx.1.le
  have huU : L*x ≤ L*q := mul_le_mul_of_nonneg_left hx.2 hL.le
  rw [poissonLaguerreBiasIntegrand, abs_div, abs_of_nonneg (sq_nonneg x)]
  rw [show L*(k : ℝ)*x = (k : ℝ)*(L*x) by ring]
  refine (div_le_div_of_nonneg_right (laguerre_bias_sub_tangent_le k hu huU) (sq_nonneg x)).trans_eq ?_
  field_simp [hx.1.ne']

private theorem poisson_bias_mean (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) ∧
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  have h := poisson_hasSum_mean r.coe_nonneg
  simp only [poisson_formula] at h
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using h.summable
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using h.tsum_eq

private theorem poisson_bias_integrable_sq (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)^2) (poissonMeasure r) := by
  have h := poisson_hasSum_second r.coe_nonneg
  simp only [poisson_formula] at h
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h.summable

private theorem poissonLaguerreBiasIntegrand_joint_integrable {L q : ℝ} (hL : 0 < L)
    (r : ℝ≥0) :
    Integrable (Function.uncurry (poissonLaguerreBiasIntegrand L))
      (((volume : Measure ℝ).restrict (Ioc 0 q)).prod (poissonMeasure r)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 q)
  let ν := poissonMeasure r
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; finiteness)
  let C := (3+Real.exp (L*q/2))*L^2
  have hi : Integrable (fun k : ℕ => C*(k : ℝ)^2) ν :=
    (poisson_bias_integrable_sq r).const_mul _
  refine (hi.comp_snd μ).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_left
    intro k
    have hLag : Continuous (fun x : ℝ => ordinaryLaguerre k (L*x)) := by
      unfold ordinaryLaguerre
      exact continuous_finsetSum (Finset.range (k+1)) fun j _ => by fun_prop
    change Measurable (fun x : ℝ =>
      (ordinaryLaguerre k (L*x)-1+L*(k : ℝ)*x)/x^2)
    have hlin : Continuous (fun x : ℝ => L*(k : ℝ)*x) := by fun_prop
    exact ((hLag.measurable.sub measurable_const).add hlin.measurable).div
      (continuous_id.pow 2).measurable
  · have hae : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Ioc (0 : ℝ) q :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact hae.mono fun p hp => poissonLaguerreBiasIntegrand_abs_le hL hp p.2

private theorem poissonLaguerreBiasIntegrand_mean {L : ℝ} (hL : 0 < L) (y : ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ k, poissonLaguerreBiasIntegrand L x k ∂poissonMeasure ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩) =
      (poissonBesselKernel x y - 1 + x*(y : ℝ))/x^2 := by
  let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
  obtain ⟨hi, hmean⟩ := poisson_bias_mean r
  have hLag := ordinaryLaguerre_integrable_poisson r (L*x)
  have hB :
      (∫ k, ordinaryLaguerre k (L*x) ∂poissonMeasure r) = poissonBesselKernel x y :=
    ordinaryLaguerre_poisson_eq_angular hx y.coe_nonneg hL
  have he (k : ℕ) : L*(k : ℝ)*x = (L*x)*(k : ℝ) := by ring
  change (∫ k, poissonLaguerreBiasIntegrand L x k ∂poissonMeasure r) = _
  simp_rw [poissonLaguerreBiasIntegrand, he]
  have hc : Integrable (fun _ : ℕ => (1 : ℝ)) (poissonMeasure r) := integrable_const 1
  have hs : Integrable (fun k => ordinaryLaguerre k (L*x)-1) (poissonMeasure r) := hLag.sub hc
  have hlin : Integrable (fun k : ℕ => L*x*(k : ℝ)) (poissonMeasure r) := hi.const_mul _
  rw [integral_div, integral_add hs hlin, integral_sub hLag hc, integral_const, probReal_univ,
    one_smul, integral_const_mul, hB, hmean]
  change (poissonBesselKernel x (y : ℝ)-1+L*x*((y : ℝ)/L))/x^2 = _
  field_simp [hL.ne'] <;> ring

private theorem poissonLaguerreBiasIntegrand_interval_mean {L q : ℝ} (hL : 0 < L)
    (hq : 0 ≤ q) (y : ℝ≥0) :
    let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
    Integrable (fun k => ∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k) (poissonMeasure r) ∧
      (∫ k, (∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k) ∂poissonMeasure r) =
        ∫ x in (0 : ℝ)..q, (poissonBesselKernel x y-1+x*(y : ℝ))/x^2 := by
  intro r
  have hj := poissonLaguerreBiasIntegrand_joint_integrable hL (q := q) r
  have hi := hj.integral_prod_right
  refine ⟨?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le hq]
    exact hi
  · have hj' :
        Integrable (Function.uncurry (poissonLaguerreBiasIntegrand L))
          (((volume : Measure ℝ).restrict (uIoc 0 q)).prod (poissonMeasure r)) := by
      rwa [uIoc_of_le hq]
    rw [← intervalIntegral_integral_swap hj']
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := by
      rw [uIcc_of_le hq] at hx
      exact hx.1
    exact poissonLaguerreBiasIntegrand_mean hL y hx0

/-- Exact expectation in the actual Poisson law for the single-symbol
Laguerre entropy estimator, including its renormalization constants. -/
theorem laguerreEntropyEstimator_poisson_expectation {J : Type*} (terms : Finset J)
    {L q c : ℝ} (b t : J → ℝ) (hL : 0 < L) (hq : 0 ≤ q)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j) (y : ℝ≥0) :
    let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
    (∫ k, laguerreEntropyEstimator terms L q c b t k ∂poissonMeasure r) =
      (∫ x in (0 : ℝ)..q, (poissonBesselKernel x y-1+x*(y : ℝ))/x^2) -
        1/q + (y : ℝ)*(Real.log (1/q)-c) +
        ∑ j ∈ terms, b j * poissonBesselKernel (t j) y := by
  intro r
  obtain ⟨hlowI, hlow⟩ := poissonLaguerreBiasIntegrand_interval_mean hL hq y
  change Integrable (fun k => ∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k)
    (poissonMeasure r) at hlowI
  change (∫ k, (∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k) ∂poissonMeasure r) = _ at hlow
  obtain ⟨hmeanI, hmean⟩ := poisson_bias_mean r
  let A (k : ℕ) := L*(k : ℝ)*(Real.log (1/q)-c)
  let B (j : J) (k : ℕ) := b j * ordinaryLaguerre k (L*t j)
  have hAI : Integrable A (poissonMeasure r) :=
    (hmeanI.const_mul L).mul_const _
  have hBI (j : J) : Integrable (B j) (poissonMeasure r) :=
    (ordinaryLaguerre_integrable_poisson r _).const_mul _
  have hx (j : J) (hj : j ∈ terms) :
      (∫ k, ordinaryLaguerre k (L*t j) ∂poissonMeasure r) =
        poissonBesselKernel (t j) y :=
    ordinaryLaguerre_poisson_eq_angular (hfreq j hj) y.coe_nonneg hL
  change (∫ k, (∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k) -
    1/q + A k + ∑ j ∈ terms, B j k ∂poissonMeasure r) = _
  have hc : Integrable (fun _ : ℕ => 1/q) (poissonMeasure r) := integrable_const _
  have hs : Integrable (fun k => (∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k)-1/q)
      (poissonMeasure r) := hlowI.sub hc
  have hsa : Integrable (fun k => (∫ x in (0 : ℝ)..q, poissonLaguerreBiasIntegrand L x k)-1/q+A k)
      (poissonMeasure r) := hs.add hAI
  have hsum : Integrable (fun k => ∑ j ∈ terms, B j k) (poissonMeasure r) :=
    integrable_finsetSum _ (fun j _ => hBI j)
  rw [integral_add hsa hsum, integral_add hs hAI, integral_sub hlowI hc, hlow,
    integral_const, probReal_univ, one_smul, integral_finsetSum terms (fun j _ => hBI j)]
  have hA : (∫ k, A k ∂poissonMeasure r) = (y : ℝ)*(Real.log (1/q)-c) := by
    simp_rw [A]
    rw [integral_mul_const, integral_const_mul, hmean]
    change L*((y : ℝ)/L)*(Real.log (1/q)-c) = _
    field_simp [hL.ne']
  have hB : ∑ j ∈ terms, ∫ k, B j k ∂poissonMeasure r =
      ∑ j ∈ terms, b j * poissonBesselKernel (t j) y := by
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [B]
    rw [integral_const_mul, hx j hj]
  rw [hA, hB]

/-- The equally weighted empirical probability law of the rescaled simplex
coordinates in the Poisson bias argument. -/
noncomputable def entropyEmpiricalWeightLaw {S : ℕ} (y : Fin S → ℝ≥0) : Measure ℝ≥0 :=
  (S : ℝ≥0∞)⁻¹ • ∑ i : Fin S, Measure.dirac (y i)

theorem entropyEmpiricalWeightLaw_probability {S : ℕ} (hS : 0 < S) (y : Fin S → ℝ≥0) :
    IsProbabilityMeasure (entropyEmpiricalWeightLaw y) := by
  refine ⟨?_⟩
  rw [entropyEmpiricalWeightLaw, smul_apply, smul_eq_mul,
    Measure.finsetSum_apply Finset.univ (fun i : Fin S => Measure.dirac (y i)) univ]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hS.ne') (ENNReal.natCast_ne_top S)

private theorem entropyEmpiricalWeightLaw_integrable {S : ℕ} (hS : 0 < S) (y : Fin S → ℝ≥0)
    (f : ℝ≥0 → ℝ) :
    Integrable f (entropyEmpiricalWeightLaw y) := by
  have hdir (i : Fin S) : Integrable f (Measure.dirac (y i)) := integrable_dirac (by simp)
  exact (integrable_finsetSum_measure.mpr fun i _ => hdir i).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hS.ne'))

/-- An empirical integral with weights one over the alphabet size is the
arithmetic average of the integrand on the actual coordinates. -/
theorem entropyEmpiricalWeightLaw_integral {S : ℕ} (y : Fin S → ℝ≥0) (f : ℝ≥0 → ℝ) :
    (∫ u, f u ∂entropyEmpiricalWeightLaw y) = (∑ i : Fin S, f (y i))/(S : ℝ) := by
  rw [entropyEmpiricalWeightLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_finsetSum_measure]
  · simp only [integral_dirac, div_eq_inv_mul]
  · exact fun _ _ => integrable_dirac (by simp)

/-- The actual empirical mean is the budget for the normalized absolute-error
average in the Poisson bias bound. -/
theorem entropyEmpirical_abs_average_le_momentNorm {S : ℕ} (hS : 0 < S)
    (y : Fin S → ℝ≥0) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    (∑ i : Fin S, |g (y i)|)/(S : ℝ) ≤
      momentNorm ((∑ i : Fin S, (y i : ℝ))/(S : ℝ)) g := by
  let P : MomentBudget ((∑ i : Fin S, (y i : ℝ))/(S : ℝ)) :=
    ⟨entropyEmpiricalWeightLaw y, entropyEmpiricalWeightLaw_probability hS y,
      entropyEmpiricalWeightLaw_integrable hS y _, (entropyEmpiricalWeightLaw_integral y _).le⟩
  have h := integral_abs_le_momentNorm P g
  change (∫ u, |g u| ∂entropyEmpiricalWeightLaw y) ≤ _ at h
  rwa [entropyEmpiricalWeightLaw_integral] at h

run_cmd do
  for declaration in #[``laguerreEntropyEstimator_poisson_expectation,
      ``entropyEmpiricalWeightLaw_probability, ``entropyEmpiricalWeightLaw_integral,
      ``entropyEmpirical_abs_average_le_momentNorm] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
