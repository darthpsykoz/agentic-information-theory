import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The small-rate Laplace contact expansion for finite exponential mixtures. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-- The positive finite exponential mixture `F` in the contact equations. -/
noncomputable def exponentialMixture {m : ℕ} (a r : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * Real.exp (-r i * t)

/-- The logarithmic contact integrand `U`. -/
noncomputable def contactIntegrand {m : ℕ} (a r : Fin m → ℝ) (multiplier t : ℝ) : ℝ :=
  Real.log (t * exponentialMixture a r t) + multiplier * t

/-- The contact Laplace transform `L`. -/
noncomputable def contactLaplace {m : ℕ} (a r : Fin m → ℝ) (multiplier z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * contactIntegrand a r multiplier t

/-- Euler's constant, in the integral form used by the manuscript. -/
noncomputable def eulerLogConstant : ℝ :=
  -(∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.log t)

private theorem integral_exp_rate {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-z * t)) = z⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hz)]
  simp [div_eq_mul_inv]

private theorem integrable_exp_rate {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t)) (Ioi (0 : ℝ)) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0

private theorem integrable_time_exp_rate {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) * t) (Ioi (0 : ℝ)) := by
  simpa only [Real.rpow_one, mul_comm, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := z)
      (by norm_num : (-1 : ℝ) < 1) one_pos hz)

private theorem integral_time_exp_rate {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * t) = (z ^ 2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hz
  norm_num [mul_comm, neg_mul, Real.rpow_ofNat, one_div] at h ⊢
  exact h

private theorem integrable_log_exp_rate {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) * Real.log t) (Ioi (0 : ℝ)) := by
  have hpow : IntegrableOn (fun t : ℝ => t ^ (- (1 : ℝ) / 2) * Real.exp (-z * t)) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 : ℝ) / 2) (p := 1)
        (by norm_num) one_pos hz)
  have hmeas : Measurable (fun t => Real.exp (-z * t) * Real.log t) := by fun_prop
  refine ((hpow.const_mul 2).add (integrable_time_exp_rate hz)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hnlt : -(2 * t ^ (- (1 : ℝ) / 2)) ≤ Real.log t := by
    linarith [Real.neg_rpow_div_le_log ht'.le (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlt : Real.log t ≤ t := Real.log_le_self ht'.le
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  have hlog : |Real.log t| ≤ 2 * t ^ (- (1 : ℝ) / 2) + t := by
    rw [abs_le]
    constructor <;> linarith [Real.rpow_nonneg ht'.le (-(1 : ℝ) / 2)]
  calc
    Real.exp (-z * t) * |Real.log t| ≤
        Real.exp (-z * t) * (2 * t ^ (- (1 : ℝ) / 2) + t) :=
      mul_le_mul_of_nonneg_left hlog (Real.exp_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

private theorem integral_log_exp_rate {z : ℝ} (hz : 0 < z) :
    z * (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log t) =
      -eulerLogConstant - Real.log z := by
  have he :
      (fun t => Real.exp (-z * t) * Real.log t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => Real.exp (-(z * t)) * Real.log ((z * t) / z)) := by
    filter_upwards with t
    rw [mul_div_cancel_left₀ _ hz.ne', neg_mul]
  rw [integral_congr_ae he, ← smul_eq_mul,
    integral_comp_mul_left_Ioi' (fun u : ℝ => Real.exp (-u) * Real.log (u / z)) 0 hz, mul_zero]
  have he' :
      (fun t => Real.exp (-t) * Real.log (t / z)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => Real.exp (-1 * t) * Real.log t - Real.log z * Real.exp (-1 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.log_div ht'.ne' hz.ne']
    simp [mul_sub, mul_comm (Real.log z)]
  rw [integral_congr_ae he',
    integral_sub (integrable_log_exp_rate one_pos) ((integrable_exp_rate one_pos).const_mul _),
    integral_const_mul, integral_exp_rate one_pos]
  simp [eulerLogConstant]

private noncomputable def mixtureRatio {m : ℕ} (a r : Fin m → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, (a i / a j) * Real.exp (-(r i - r j) * t)

private theorem mixtureRatio_nonneg {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (t : ℝ) : 0 ≤ mixtureRatio a r j t := by
  unfold mixtureRatio
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (ha i).le (ha j).le) (Real.exp_nonneg _))

private theorem exponentialMixture_factor {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (haj : 0 < a j) (t : ℝ) :
    exponentialMixture a r t = (a j * Real.exp (-r j * t)) * (1 + mixtureRatio a r j t) := by
  classical
  unfold exponentialMixture mixtureRatio
  rw [mul_add, mul_one, Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    add_comm (∑ i ∈ Finset.univ.erase j, a i * Real.exp (-r i * t))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    a i * Real.exp (-r i * t) =
        a i * (Real.exp (-r j * t) * Real.exp (-(r i - r j) * t)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := by field_simp

private theorem contactIntegrand_split {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (multiplier : ℝ) {t : ℝ} (ht : 0 < t) :
    contactIntegrand a r multiplier t =
      Real.log t + Real.log (a j) + (multiplier - r j) * t + Real.log (1 + mixtureRatio a r j t) := by
  have he := (Real.exp_pos (-r j * t)).ne'
  have ha' := (ha j).ne'
  have hratio : 0 < 1 + mixtureRatio a r j t := by linarith [mixtureRatio_nonneg (r := r) j ha t]
  unfold contactIntegrand
  rw [exponentialMixture_factor j (ha j), Real.log_mul ht.ne' (mul_ne_zero (mul_ne_zero ha' he) hratio.ne'),
    Real.log_mul (mul_ne_zero ha' he) hratio.ne', Real.log_mul ha' he, Real.log_exp]
  ring

private theorem ratio_log_bounds {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (t : ℝ) :
    0 ≤ Real.log (1 + mixtureRatio a r j t) ∧
      Real.log (1 + mixtureRatio a r j t) ≤ mixtureRatio a r j t := by
  have h : 1 ≤ 1 + mixtureRatio a r j t := by linarith [mixtureRatio_nonneg (r := r) j ha t]
  exact ⟨Real.log_nonneg h, by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)]⟩

private theorem integrable_ratio_log_exp {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, r j ≤ r i) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) (Ioi 0) := by
  have hm : Measurable (fun t => Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) := by
    unfold mixtureRatio
    fun_prop
  let C := ∑ i ∈ Finset.univ.erase j, a i / a j
  refine ((integrable_exp_rate hz).const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hC : mixtureRatio a r j t ≤ C := by
    unfold mixtureRatio C
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr (hr i))) (le_of_lt ht))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (div_nonneg (ha i).le (ha j).le)
  obtain ⟨hlo, hhi⟩ := ratio_log_bounds j ha t
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hlo), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hhi.trans hC) (Real.exp_nonneg _)

/-- The exact three leading terms of the small-rate contact formula, with
the nonnegative logarithmic correction for the faster exponentials. -/
theorem contact_laplace_split {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, r j ≤ r i) (multiplier : ℝ) {z : ℝ} (hz : 0 < z) :
    z * contactLaplace a r multiplier z =
      (multiplier - r j) / z - Real.log z + Real.log (a j) - eulerLogConstant +
      z * (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) := by
  have he : (fun t => Real.exp (-z * t) * contactIntegrand a r multiplier t)
      =ᵐ[volume.restrict (Ioi 0)] (fun t =>
        (Real.exp (-z * t) * Real.log t + Real.log (a j) * Real.exp (-z * t)) +
        (multiplier - r j) * (Real.exp (-z * t) * t) +
        Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [contactIntegrand_split j ha multiplier ht]
    ring
  have hC := (integrable_exp_rate hz).const_mul (Real.log (a j))
  have hT := (integrable_time_exp_rate hz).const_mul (multiplier - r j)
  have hL := integrable_log_exp_rate hz
  have hR := integrable_ratio_log_exp j ha hr hz
  have hLC : IntegrableOn (fun t => Real.exp (-z * t) * Real.log t +
      Real.log (a j) * Real.exp (-z * t)) (Ioi 0) := hL.add hC
  have hLCT : IntegrableOn (fun t => Real.exp (-z * t) * Real.log t +
      Real.log (a j) * Real.exp (-z * t) +
      (multiplier - r j) * (Real.exp (-z * t) * t)) (Ioi 0) := hLC.add hT
  unfold contactLaplace
  rw [integral_congr_ae he, integral_add hLCT hR, integral_add hLC hT, integral_add hL hC,
    integral_const_mul, integral_const_mul, integral_exp_rate hz, integral_time_exp_rate hz]
  simp only [mul_add]
  rw [integral_log_exp_rate hz]
  field_simp
  ring

/-- The Laplace contact inequality on the admissible rates forces at least
one mixture rate at or below the multiplier, as in Theorem 1. -/
theorem slowest_rate_le_multiplier {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, r j ≤ r i) (multiplier : ℝ)
    (hcontact : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ contactLaplace a r multiplier z) :
    r j ≤ multiplier := by
  let C := ∑ i ∈ Finset.univ.erase j, a i / a j
  have hb {z : ℝ} (hz : 0 < z) :
      z * (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) ≤ C := by
    have hi : (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) ≤
        ∫ t in Ioi (0 : ℝ), C * Real.exp (-z * t) := by
      apply integral_mono_ae (integrable_ratio_log_exp j ha hr hz) ((integrable_exp_rate hz).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hC : mixtureRatio a r j t ≤ C := by
        unfold mixtureRatio C
        refine Finset.sum_le_sum fun i _ => ?_
        have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr (hr i))) (le_of_lt ht))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h (div_nonneg (ha i).le (ha j).le)
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left ((ratio_log_bounds j ha t).2.trans hC) (Real.exp_nonneg _)
    rw [integral_const_mul, integral_exp_rate hz] at hi
    have he : z * (C * z⁻¹) = C := by field_simp
    exact (mul_le_mul_of_nonneg_left hi hz.le).trans_eq he
  let K := Real.log (a j) - eulerLogConstant + C
  have hsmall : Tendsto (fun z : ℝ => multiplier - r j - z * Real.log z + z * K)
      (𝓝[>] 0) (𝓝 (multiplier - r j)) := by
    have h₁ : Tendsto (fun z : ℝ => z * Real.log z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    have h₂ : Tendsto (fun z : ℝ => z * K) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, id_eq] using
        ((tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const K
    simpa only [sub_zero, add_zero] using (h₁.const_sub (multiplier - r j)).add h₂
  refine sub_nonneg.mp (ge_of_tendsto hsmall ?_)
  have hnear : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear.eventually_lt_const zero_lt_one] with z hz hz₁
  have hz' : 0 < z := hz
  have hnonneg := mul_nonneg hz'.le (hcontact z ⟨hz', hz₁.le⟩)
  rw [contact_laplace_split j ha hr multiplier hz'] at hnonneg
  have h := mul_nonneg hz'.le hnonneg
  have he : z * ((multiplier - r j) / z) = multiplier - r j := by field_simp
  simp only [mul_add, mul_sub, he] at h
  linarith [mul_le_mul_of_nonneg_left (hb hz') hz'.le, show z * K =
    z * Real.log (a j) - z * eulerLogConstant + z * C by unfold K; ring]

/-- The small-rate expansion in Theorem 1 with an explicit uniform linear
bound on the nonnegative remainder when the slow rate is unique. -/
theorem contact_laplace_small_rate_bound {m : ℕ} {a r : Fin m → ℝ} (j : Fin m)
    (ha : ∀ i, 0 < a i) (hr : ∀ i ≠ j, r j < r i) (multiplier : ℝ) {z : ℝ} (hz : 0 < z) :
    let error := z * contactLaplace a r multiplier z -
      ((multiplier - r j) / z - Real.log z + Real.log (a j) - eulerLogConstant)
    0 ≤ error ∧ error ≤ z * ∑ i ∈ Finset.univ.erase j, a i / (a j * (r i - r j)) := by
  classical
  have hrle (i : Fin m) : r j ≤ r i := by
    by_cases h : i = j
    · simp [h]
    · exact (hr i h).le
  have hfast (i : Fin m) (hi : i ∈ Finset.univ.erase j) : 0 < r i - r j :=
    sub_pos.mpr (hr i (Finset.mem_erase.mp hi).1)
  have hpiece (i : Fin m) (hi : i ∈ Finset.univ.erase j) :
      IntegrableOn (fun t => (a i / a j) * Real.exp (-(r i - r j) * t)) (Ioi (0 : ℝ)) :=
    (integrable_exp_rate (hfast i hi)).const_mul _
  have hratioI : IntegrableOn (mixtureRatio a r j) (Ioi 0) :=
    integrable_finsetSum _ hpiece
  have hratioExact : (∫ t in Ioi (0 : ℝ), mixtureRatio a r j t) =
      ∑ i ∈ Finset.univ.erase j, a i / (a j * (r i - r j)) := by
    unfold mixtureRatio
    rw [integral_finsetSum _ hpiece]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul, integral_exp_rate (hfast i hi)]
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t) :=
    integral_nonneg fun t => mul_nonneg (Real.exp_nonneg _) (ratio_log_bounds j ha t).1
  have hbound : (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log (1 + mixtureRatio a r j t)) ≤
      ∑ i ∈ Finset.univ.erase j, a i / (a j * (r i - r j)) := by
    rw [← hratioExact]
    apply integral_mono_ae (integrable_ratio_log_exp j ha hrle hz) hratioI
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hle := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) ht'.le)
    obtain ⟨hlo, hhi⟩ := ratio_log_bounds (r := r) j ha t
    exact (mul_le_of_le_one_left hlo hle).trans hhi
  dsimp
  rw [contact_laplace_split j ha hrle multiplier hz, add_sub_cancel_left]
  exact ⟨mul_nonneg hz.le h0, mul_le_mul_of_nonneg_left hbound hz.le⟩

/-- Scaling the coefficients, rates, and multiplier by the same positive
number sends the contact integrand at `t` to its original value at `k * t`. -/
theorem contact_integrand_dilation {m : ℕ} (a r : Fin m → ℝ) (multiplier k t : ℝ) :
    contactIntegrand (fun i => k * a i) (fun i => k * r i) (k * multiplier) t =
      contactIntegrand a r multiplier (k * t) := by
  have hF : exponentialMixture (fun i => k * a i) (fun i => k * r i) t =
      k * exponentialMixture a r (k * t) := by
    unfold exponentialMixture
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(k * r i) * t = -r i * (k * t) by ring]
    ring
  unfold contactIntegrand
  rw [hF, show t * (k * exponentialMixture a r (k * t)) =
    (k * t) * exponentialMixture a r (k * t) by ring]
  ring

/-- The exact common-dilation law for the contact Laplace transform in
Theorem 2. -/
theorem contact_laplace_dilation {m : ℕ} (a r : Fin m → ℝ) (multiplier : ℝ)
    {k : ℝ} (hk : 0 < k) (z : ℝ) :
    contactLaplace (fun i => k * a i) (fun i => k * r i) (k * multiplier) z =
      k⁻¹ * contactLaplace a r multiplier (z / k) := by
  unfold contactLaplace
  have hs := integral_comp_mul_left_Ioi (fun v => Real.exp (-(z / k) * v) *
    contactIntegrand a r multiplier v) 0 hk
  rw [mul_zero, smul_eq_mul] at hs
  rw [← hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change Real.exp (-z * t) *
      contactIntegrand (fun i => k * a i) (fun i => k * r i) (k * multiplier) t =
    Real.exp (-(z / k) * (k * t)) * contactIntegrand a r multiplier (k * t)
  rw [contact_integrand_dilation]
  congr 2
  field_simp

/-- The same dilation scales the first derivative by `k⁻²`, so the
stationary contact equalities are preserved. -/
theorem contact_laplace_deriv_dilation {m : ℕ} (a r : Fin m → ℝ) (multiplier : ℝ)
    {k : ℝ} (hk : 0 < k) (z : ℝ) :
    deriv (contactLaplace (fun i => k * a i) (fun i => k * r i) (k * multiplier)) z =
      (k ^ 2)⁻¹ * deriv (contactLaplace a r multiplier) (z / k) := by
  rw [show contactLaplace (fun i => k * a i) (fun i => k * r i) (k * multiplier) =
    (fun s => k⁻¹ * contactLaplace a r multiplier (k⁻¹ * s)) from
      funext fun s => by rw [contact_laplace_dilation a r multiplier hk, div_eq_mul_inv, mul_comm s],
    deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm z, ← inv_pow, pow_two, mul_assoc]

run_cmd do
  for result in #[``exponentialMixture, ``contactIntegrand, ``contactLaplace, ``eulerLogConstant,
      ``contact_laplace_split, ``slowest_rate_le_multiplier, ``contact_laplace_small_rate_bound,
      ``contact_integrand_dilation, ``contact_laplace_dilation, ``contact_laplace_deriv_dilation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
