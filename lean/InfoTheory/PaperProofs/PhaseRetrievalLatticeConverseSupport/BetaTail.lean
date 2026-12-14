import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Scalar Beta tail for the real and complex projection laws in Lemma 1. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open MeasureTheory ProbabilityTheory Real Set

private theorem gamma_ratio_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Gamma (p + q) / Gamma q ≤ (p + q)^p := by
  let y := p + q
  have hy : 0 < y := add_pos hp hq
  have h := convexOn_log_Gamma.slope_mono_adjacent (x := q) (y := y) (z := y + 1)
    hq (by change 0 < y + 1; positivity) (by dsimp [y]; linarith) (by linarith)
  simp only [Function.comp_apply, Gamma_add_one hy.ne',
    log_mul hy.ne' (Gamma_pos_of_pos hy).ne'] at h
  rw [show y - q = p by dsimp [y]; ring, show y + 1 - y = 1 by ring,
    div_one, add_sub_cancel_right] at h
  have h' := (div_le_iff₀ hp).mp h
  have hlog : log (Gamma y / Gamma q) ≤ log y * p := by
    rwa [log_div (Gamma_pos_of_pos hy).ne' (Gamma_pos_of_pos hq).ne']
  have he := exp_le_exp.mpr hlog
  simpa only [exp_log (div_pos (Gamma_pos_of_pos hy) (Gamma_pos_of_pos hq)),
    rpow_def_of_pos hy, y] using he

private theorem gamma_one_add_ge {p : ℝ} (hp : 0 < p) :
    (p / exp 1)^p ≤ Gamma (p + 1) := by
  have he : Gamma (p+1) = ∫ v in Ioi 0, v ^ p * exp (-v) := by
    rw [Gamma_eq_integral (by positivity), show p + 1 - 1 = p by ring]
    simp only [mul_comm]
  have hI : IntegrableOn (fun v : ℝ => v^p * exp (-v)) (Ioi 0) := by
    simpa only [show p + 1 - 1 = p by ring, mul_comm] using
      (GammaIntegral_convergent (s := p+1) (by positivity))
  have h₁ : (∫ v in Ioi p, p^p * exp (-v)) ≤ ∫ v in Ioi p, v^p * exp (-v) := by
    refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi p).const_mul _) (hI.mono_set ?_)
      measurableSet_Ioi fun v hv => ?_
    · exact Ioi_subset_Ioi hp.le
    · exact mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le hv.le hp.le) (exp_pos _).le
  have h₂ : (∫ v in Ioi p, v^p * exp (-v)) ≤ ∫ v in Ioi 0, v^p * exp (-v) :=
    setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
      mul_nonneg (rpow_nonneg (le_of_lt hv) _) (exp_pos _).le)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hp.le))
  rw [integral_const_mul, integral_exp_neg_Ioi] at h₁
  rw [he, div_rpow hp.le (exp_pos _).le, ← exp_mul, one_mul]
  simpa only [exp_neg, div_eq_mul_inv] using h₁.trans h₂

private theorem beta_coefficient_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Gamma (p+q) / (Gamma (p+1) * Gamma q) ≤ (exp 1 * (p+q) / p)^p := by
  have ha := gamma_ratio_le hp hq
  have hb := gamma_one_add_ge hp
  have hc : 0 < (p / exp 1)^p := rpow_pos_of_pos (div_pos hp (exp_pos _)) _
  have hd : 0 < Gamma (p+1) := Gamma_pos_of_pos (by positivity)
  have hnum : 0 ≤ Gamma (p+q) / Gamma q := div_nonneg (Gamma_pos_of_pos (add_pos hp hq)).le
    (Gamma_pos_of_pos hq).le
  calc
    _ = (Gamma (p+q) / Gamma q) / Gamma (p+1) := by ring
    _ ≤ (p+q)^p / (p / exp 1)^p :=
      (div_le_div_of_nonneg_left hnum hc hb).trans (div_le_div_of_nonneg_right ha hc.le)
    _ = _ := by rw [← div_rpow (by positivity) (by positivity)]; congr 1; field_simp

private theorem betaIntegral_Ioc_le {p q θ : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    betaMeasure p q (Iic θ) ≤ ENNReal.ofReal (Gamma (p+q) / (Gamma (p+1) * Gamma q) * θ^p) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let g := fun s : ℝ => (1 / beta p q) * s ^ (p-1)
  have hg : IntegrableOn g (Ioc 0 θ) := by
    have h : IntervalIntegrable (fun s : ℝ => s^(p-1)) volume 0 θ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.le).mp h).const_mul _
  have hz : betaMeasure p q (Iic 0) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic (fun s hs => betaPDF_eq_zero_of_nonpos hs)
  have hpart : Iic θ = Iic 0 ∪ Ioc 0 θ := (Iic_union_Ioc_eq_Iic hθ.le).symm
  rw [hpart, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hz, zero_add,
    betaMeasure, withDensity_apply _ measurableSet_Ioc]
  calc
    _ ≤ ∫⁻ s in Ioc 0 θ, ENNReal.ofReal (g s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [betaPDF_of_pos_lt_one hs.1 (hs.2.trans_lt hθ₁)]
      apply ENNReal.ofReal_le_ofReal
      have hc : (1 - s)^(q-1) ≤ 1 := rpow_le_one (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
      exact mul_le_of_le_one_right (mul_nonneg (one_div_pos.mpr (beta_pos hp hq₀)).le
        (rpow_nonneg hs.1.le _)) hc
    _ = ENNReal.ofReal (Gamma (p+q) / (Gamma (p+1) * Gamma q) * θ^p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_restrict_of_forall_mem measurableSet_Ioc
        fun s hs => mul_nonneg (one_div_pos.mpr (beta_pos hp hq₀)).le (rpow_nonneg hs.1.le _))]
      congr 1
      rw [← intervalIntegral.integral_of_le hθ.le]
      unfold g
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p-1)),
        sub_add_cancel, zero_rpow hp.ne', sub_zero, beta, Gamma_add_one hp.ne']
      field_simp [(Gamma_pos_of_pos hp).ne', (Gamma_pos_of_pos hq₀).ne',
        (Gamma_pos_of_pos (add_pos hp hq₀)).ne', hp.ne']

/-- The scalar law used in Lemma 1: the exact normalized Beta measure, with its explicit constant. -/
theorem betaMeasure_projection_tail {p q t r : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (ht : 0 < t)
    (hr : 0 < r) :
    betaMeasure p q (Iic ((t/r)^2)) ≤ ENNReal.ofReal ((exp 1 * (p+q)/p * (t/r)^2)^p) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let θ := (t/r)^2
  have hθ : 0 < θ := sq_pos_of_pos (div_pos ht hr)
  by_cases hθ₁ : θ < 1
  · have h := betaIntegral_Ioc_le hp hq hθ hθ₁
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_rpow (by positivity : 0 ≤ exp 1 * (p+q)/p) hθ.le]
    exact mul_le_mul_of_nonneg_right (beta_coefficient_le hp hq₀) (rpow_nonneg hθ.le _)
  · letI := isProbabilityMeasureBeta hp hq₀
    have he : 1 ≤ exp 1 * (p+q)/p := by
      apply (le_div_iff₀ hp).mpr
      have ha : 1 ≤ exp (1:ℝ) := by simpa only [exp_zero] using exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
      nlinarith only [mul_le_mul_of_nonneg_right ha (add_pos hp hq₀).le, hq₀]
    have hz : 1 ≤ (exp 1 * (p+q)/p * θ)^p := by
      apply one_le_rpow _ hp.le
      calc
        1 = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul he (le_of_not_gt hθ₁) zero_le_one (zero_le_one.trans he)
    exact (measure_mono (subset_univ _)).trans (by simpa using ENNReal.ofReal_le_ofReal hz)

/-- The scalar Beta estimate with the manuscript's field and dimension parameters. -/
theorem betaMeasure_lattice_projection_tail {β d k : ℕ} (hβ : β = 1 ∨ β = 2)
    (hk : 1 ≤ k) (hd : 2 ≤ β * (d-1)) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    let p := (β : ℝ) * k / 2
    let q := (β : ℝ) * (d-1 : ℕ) / 2
    betaMeasure p q (Iic ((t/r)^2)) ≤
      ENNReal.ofReal ((sqrt (exp 1 * ((d + k : ℝ)-1)/k) * (t/r)) ^ (β*k)) ∧
    ENNReal.ofReal ((sqrt (exp 1 * ((d + k : ℝ)-1)/k) * (t/r)) ^ (β*k)) ≤
      ENNReal.ofReal ((sqrt (exp 1 * (d + k : ℝ)/k) * (t/r)) ^ (β*k)) := by
  let p := (β : ℝ) * k / 2
  let q := (β : ℝ) * (d-1 : ℕ) / 2
  have hβ' : (0 : ℝ) < β := by rcases hβ with h | h <;> simp [h]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd' : 1 ≤ d := by
    by_contra! h
    have hz : d-1 = 0 := by omega
    simp [hz] at hd
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 1 ≤ q := by
    have h : (2 : ℝ) ≤ (β : ℝ) * (d-1 : ℕ) := by exact_mod_cast hd
    dsimp [q]
    linarith
  have he : exp 1 * (p+q)/p = exp 1 * ((d + k : ℝ)-1)/k := by
    dsimp [p,q]
    rw [Nat.cast_sub hd']
    push_cast
    field_simp [hβ'.ne', hk'.ne']
    ring
  let a := exp 1 * ((d+k : ℝ)-1)/k
  have hea : exp 1 * (p+q)/p = a := he
  have ha : 0 ≤ a := by rw [← hea]; positivity
  have hs : (sqrt a * (t/r))^2 = a * (t/r)^2 := by rw [mul_pow, sq_sqrt ha]
  have hpow : (a * (t/r)^2)^p = (sqrt a * (t/r)) ^ (β*k) := by
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    dsimp [p]
    push_cast
    ring
  change betaMeasure p q (Iic ((t/r)^2)) ≤ ENNReal.ofReal ((sqrt a * (t/r)) ^ (β*k)) ∧ _
  constructor
  · simpa only [hea, hpow] using betaMeasure_projection_tail hp hq ht hr
  · apply ENNReal.ofReal_le_ofReal
    have hbase : sqrt a ≤ sqrt (exp 1 * (d + k : ℝ)/k) := by
      apply sqrt_le_sqrt
      dsimp [a]
      gcongr <;> linarith
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hbase (div_pos ht hr).le) _

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
