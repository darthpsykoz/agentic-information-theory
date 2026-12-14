import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-! The angular transform and weighted cosine tail in Lemma 8. -/

open MeasureTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Circular average of a real profile on the one-dimensional frequency axis. -/
noncomputable def cosineAngularAverage (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2*Real.pi), f (u * Real.cos θ)) / (2*Real.pi)

/-- Circular averaging preserves continuity of the frequency profile. -/
theorem cosineAngularAverage_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (cosineAngularAverage f) := by
  have h : 0 ≤ 2 * Real.pi := by positivity
  have he (u : ℝ) : (∫ θ in (0 : ℝ)..(2*Real.pi), f (u * Real.cos θ)) =
      ∫ θ in Icc (0 : ℝ) (2*Real.pi), f (u * Real.cos θ) := by
    rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  have hc : Continuous (fun u => ∫ θ in Icc (0 : ℝ) (2*Real.pi), f (u*Real.cos θ)) :=
    continuous_parametric_integral_of_continuous
      (f := fun u θ => f (u * Real.cos θ))
      (hf.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))) isCompact_Icc
  have hfun : cosineAngularAverage f =
      fun u => (∫ θ in Icc (0 : ℝ) (2*Real.pi), f (u*Real.cos θ))/(2*Real.pi) := by
    funext u
    exact congrArg (fun z => z/(2*Real.pi)) (he u)
  rw [hfun]
  exact hc.div_const _

/-- A cosine gap gives the matching gap for the circular average, including
both frequency endpoints. -/
theorem cosineAngularAverage_zero {f : ℝ → ℝ} {D u : ℝ}
    (hgap : ∀ x ∈ Icc (-D) D, f x = 0) (hu : |u| ≤ D) :
    cosineAngularAverage f u = 0 := by
  have hz (θ : ℝ) : f (u * Real.cos θ) = 0 := by
    apply hgap
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hu
  simp [cosineAngularAverage, hz]

private theorem tailWeight_integrable :
    IntegrableOn (fun u : ℝ => (u^3)⁻¹) (Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with u hu
  have hp : 0 ≤ u := (zero_lt_one.trans (mem_Ioi.mp hu)).le
  simp only [Real.rpow_neg hp, Real.rpow_ofNat]

private theorem scaled_tail (f : ℝ → ℝ) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (hf : IntegrableOn (fun v : ℝ => f v * (v^3)⁻¹) (Ioi 1))
    (hgap : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0) :
    (∫ u in Ioi (1 : ℝ), f (u*a) * (u^3)⁻¹) =
      a^2 * ∫ v in Ioi (1 : ℝ), f v * (v^3)⁻¹ := by
  have hscale := integral_comp_mul_right_Ioi (fun v => f v * (v^3)⁻¹) 1 ha₀
  simp only [one_mul, smul_eq_mul] at hscale
  have hm : (∫ u in Ioi (1 : ℝ), f (u*a) * (u^3)⁻¹) =
      a^3 * ∫ u in Ioi (1 : ℝ), f (u*a) * ((u*a)^3)⁻¹ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hpos : 0 < u := zero_lt_one.trans (mem_Ioi.mp hu)
    field_simp [ha₀.ne', hpos.ne']
  have ha : a^3 * a⁻¹ = a^2 := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ ha₀.ne', mul_one]
  rw [hm, hscale, ← mul_assoc, ha]
  congr 1
  rw [← Ioc_union_Ioi_eq_Ioi ha₁]
  have hzero : EqOn (fun v : ℝ => f v * (v^3)⁻¹) (fun _ => 0) (Ioc a 1) := by
    intro v hv
    simp [hgap v ⟨(ha₀.trans hv.1).le,hv.2⟩]
  have hzint : IntegrableOn (fun v : ℝ => f v * (v^3)⁻¹) (Ioc a 1) :=
    (integrable_zero ℝ ℝ (volume.restrict (Ioc a 1))).congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hzero.symm))
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hzint hf,
    setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero, zero_add]

private theorem scaled_tail_of_abs_le_one (f : ℝ → ℝ) (heven : Function.Even f)
    (hf : IntegrableOn (fun v : ℝ => f v * (v^3)⁻¹) (Ioi 1))
    (hgap : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0) {c : ℝ} (hc : |c| ≤ 1) :
    (∫ u in Ioi (1 : ℝ), f (u*c) * (u^3)⁻¹) =
      c^2 * ∫ v in Ioi (1 : ℝ), f v * (v^3)⁻¹ := by
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · have hp : 0 < -c := neg_pos.mpr hneg
    have h₁ : -c ≤ 1 := by simpa [abs_of_neg hneg] using hc
    have he (u : ℝ) : f (u*c) = f (u*(-c)) := by
      rw [mul_neg, heven (u*c)]
    simp_rw [he]
    simpa only [neg_sq] using scaled_tail f hp h₁ hf hgap
  · subst c
    have hz := hgap 0 (by simp)
    simp [hz]
  · exact scaled_tail f hpos (by simpa [abs_of_pos hpos] using hc) hf hgap

/-- The circular average doubles the cubic tail integral of an even profile
vanishing on the unit interval. Absolute product integrability justifies Fubini. -/
theorem cosineAngularAverage_cubic_tail {f : ℝ → ℝ} (hf : Continuous f)
    (heven : Function.Even f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, f s = 0) :
    2 * (∫ u in Ioi (1 : ℝ), cosineAngularAverage f u * (u^3)⁻¹) =
      ∫ v in Ioi (1 : ℝ), f v * (v^3)⁻¹ := by
  let μ := (volume : Measure ℝ).restrict (Ioi 1)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let F (p : ℝ × ℝ) : ℝ := f (p.1 * Real.cos p.2) * (p.1^3)⁻¹
  change 2 * (∫ u, cosineAngularAverage f u * (u^3)⁻¹ ∂μ) =
    ∫ v, f v * (v^3)⁻¹ ∂μ
  have hv : 0 ≤ 2 * Real.pi := by positivity
  have hi : Integrable (fun u : ℝ => f u * (u^3)⁻¹) μ := by
    refine (tailWeight_integrable.const_mul M).mono' (hf.aestronglyMeasurable.mul
      tailWeight_integrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with u hu
    have hpos : 0 ≤ u := (zero_lt_one.trans (mem_Ioi.mp hu)).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (u^3)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hM u) (by positivity)
  have hiF : Integrable F (μ.prod ν) := by
    have hbase : Integrable (fun p : ℝ × ℝ => (p.1^3)⁻¹) (μ.prod ν) :=
      tailWeight_integrable.comp_fst ν
    have hmeas : Continuous (fun p : ℝ × ℝ => f (p.1 * Real.cos p.2)) :=
      hf.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
    refine (hbase.const_mul M).mono' (hmeas.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
    have hu : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, p.1 ∈ Ioi (1 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2 <| by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact Filter.Eventually.of_forall fun _ => hu
    filter_upwards [hu] with p hp
    have hpos : 0 ≤ p.1 := (zero_lt_one.trans (mem_Ioi.mp hp)).le
    change ‖f (p.1 * Real.cos p.2) * (p.1^3)⁻¹‖ ≤ M * (p.1^3)⁻¹
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (p.1^3)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have houter :
      (∫ u, cosineAngularAverage f u * (u^3)⁻¹ ∂μ) =
        (2*Real.pi)⁻¹ * ∫ u, (∫ θ, F (u, θ) ∂ν) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [cosineAngularAverage, intervalIntegral.integral_of_le hv, F, ν, integral_mul_const]
    ring
  rw [houter, (integral_prod F hiF).symm.trans (integral_prod_symm F hiF)]
  have hinner :
      (∫ θ, (∫ u, F (u, θ) ∂μ) ∂ν) =
        ∫ θ, Real.cos θ ^ 2 * (∫ v, f v * (v^3)⁻¹ ∂μ) ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => ?_
    change (∫ u in Ioi (1 : ℝ), f (u*Real.cos θ) * (u^3)⁻¹) = _
    exact scaled_tail_of_abs_le_one f heven hi hgap (Real.abs_cos_le_one θ)
  rw [hinner, integral_mul_const]
  have hcos : (∫ θ, Real.cos θ^2 ∂ν) = Real.pi := by
    change (∫ θ in Ioc (0 : ℝ) (2*Real.pi), Real.cos θ^2) = _
    rw [← intervalIntegral.integral_of_le hv, integral_cos_sq]
    simp
  rw [hcos]
  field_simp [Real.pi_ne_zero]

/-- Lemma 8(2) after the angular representation of the Bessel transform and the
cosine gap. The original spectral variable is the square of the cosine frequency. -/
theorem cosineAngularAverage_spectral_tail {f : ℝ → ℝ} (hf : Continuous f)
    (heven : Function.Even f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, f s = 0) :
    (∫ t in Ioi (1 : ℝ), cosineAngularAverage f (Real.sqrt t) * t ^ (-(2 : ℝ))) =
      ∫ v in Ioi (1 : ℝ), f v * (v^3)⁻¹ := by
  have h := integral_comp_rpow_Ioi_of_pos'
    (g := fun t => cosineAngularAverage f (Real.sqrt t) * t ^ (-(2 : ℝ)))
    (p := (2 : ℝ)) (by norm_num) (c := (1 : ℝ)) zero_le_one
  simp only [Real.one_rpow, show (2 : ℝ)-1 = 1 by norm_num,
    Real.rpow_one, smul_eq_mul, Real.rpow_ofNat] at h
  rw [← h, ← cosineAngularAverage_cubic_tail hf heven hM hgap, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hpos : 0 < u := zero_lt_one.trans (mem_Ioi.mp hu)
  dsimp only
  rw [Real.sqrt_sq hpos.le, Real.rpow_neg (sq_nonneg u), Real.rpow_ofNat, ← pow_mul]
  field_simp [hpos.ne']
  ring

private noncomputable def angularPrimitive (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, cosineAngularAverage f (z * Real.sin θ) * Real.sin θ) / 2

private theorem cosine_sine_moment (j : ℕ) :
    ((∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*j)) *
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ^(2*j+1))) / ((2*Real.pi)*2) =
        1 / (2*(j : ℝ)+1) := by
  induction j with
  | zero =>
    simp
    field_simp [Real.pi_ne_zero]
    norm_num
  | succ j ih =>
    have hc : (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*(j+1))) =
        (2*(j : ℝ)+1)/(2*(j : ℝ)+2) *
          (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*j)) := by
      rw [show 2*(j+1) = 2*j+2 by omega, integral_cos_pow]
      simp
    have hs : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ^(2*(j+1)+1)) =
        (2*(j : ℝ)+2)/(2*(j : ℝ)+3) *
          (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ^(2*j+1)) := by
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, integral_sin_pow]
      simp only [Real.sin_pi, Real.sin_zero, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hc, hs]
    calc
      _ = (((∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*j)) *
          (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ^(2*j+1))) / ((2*Real.pi)*2)) *
          ((2*(j : ℝ)+1)/(2*(j : ℝ)+3)) := by
        field_simp
      _ = _ := by
        rw [ih]
        push_cast
        field_simp
        ring

private theorem cosineAngularAverage_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (u : ℝ) : cosineAngularAverage (f+g) u =
      cosineAngularAverage f u + cosineAngularAverage g u := by
  have hi (h : ℝ → ℝ) (hc : Continuous h) :
      IntervalIntegrable (fun θ => h (u*Real.cos θ)) volume 0 (2*Real.pi) :=
    (hc.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  simp only [cosineAngularAverage, Pi.add_apply, intervalIntegral.integral_add (hi f hf) (hi g hg),
    add_div]

private theorem angularPrimitive_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (z : ℝ) : angularPrimitive (f+g) z = angularPrimitive f z + angularPrimitive g z := by
  have hi (h : ℝ → ℝ) (hc : Continuous h) :
      IntervalIntegrable (fun θ => cosineAngularAverage h (z*Real.sin θ)*Real.sin θ)
        volume 0 Real.pi :=
    (((cosineAngularAverage_continuous hc).comp
      (continuous_const.mul Real.continuous_sin)).mul Real.continuous_sin).intervalIntegrable _ _
  simp only [angularPrimitive, cosineAngularAverage_add hf hg, add_mul,
    intervalIntegral.integral_add (hi f hf) (hi g hg), add_div]

private theorem angularPrimitive_evenMonomial (a : ℝ) (j : ℕ) (z : ℝ) :
    angularPrimitive (fun x => a * x^(2*j)) z = ∫ v in (0 : ℝ)..1, a * (z*v)^(2*j) := by
  have hA (u : ℝ) : cosineAngularAverage (fun x => a * x^(2*j)) u =
      ((a*u^(2*j))/(2*Real.pi)) * (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*j)) := by
    simp_rw [cosineAngularAverage, mul_pow, ← mul_assoc, intervalIntegral.integral_const_mul]
    ring
  let C := ∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ^(2*j)
  have he (θ : ℝ) : cosineAngularAverage (fun x => a * x^(2*j)) (z*Real.sin θ) * Real.sin θ =
      (a*z^(2*j)*C/(2*Real.pi)) * Real.sin θ^(2*j+1) := by
    rw [hA, mul_pow, pow_succ]
    change (a * (z^(2*j)*Real.sin θ^(2*j))/(2*Real.pi)) * C * Real.sin θ = _
    ring
  unfold angularPrimitive
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [mul_pow z, ← mul_assoc, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  have hm := cosine_sine_moment j
  change C * _ / _ = _ at hm
  calc
    _ = (a*z^(2*j)) * (C * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ^(2*j+1)) /
        ((2*Real.pi)*2)) := by ring
    _ = _ := by rw [hm]; ring

private theorem angularPrimitive_polynomial (p : Polynomial ℝ) (z : ℝ) :
    angularPrimitive (fun x => p.eval (x^2)) z =
      ∫ v in (0 : ℝ)..1, p.eval ((z*v)^2) := by
  have hcont (p : Polynomial ℝ) : Continuous (fun x : ℝ => p.eval (x^2)) :=
    p.continuous.comp (continuous_id.pow 2)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun x : ℝ => (p+q).eval (x^2)) =
        (fun x : ℝ => p.eval (x^2)) + (fun x : ℝ => q.eval (x^2)) := by
      funext x
      simp
    have hi (p : Polynomial ℝ) : IntervalIntegrable
        (fun v => p.eval ((z*v)^2)) volume 0 1 :=
      ((hcont p).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [he, angularPrimitive_add (hcont p) (hcont q), hp, hq, ← intervalIntegral.integral_add (hi p) (hi q)]
    simp only [Polynomial.eval_add]
  | monomial j a =>
    simpa only [Polynomial.eval_monomial, ← pow_mul] using angularPrimitive_evenMonomial a j z

private theorem cosineAngularAverage_abs_sub_le {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {z D ε : ℝ} (hz : |z| ≤ D)
    (hfg : ∀ x, |x| ≤ D → |f x-g x| ≤ ε) :
    |cosineAngularAverage f z - cosineAngularAverage g z| ≤ ε := by
  unfold cosineAngularAverage
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 2*Real.pi by positivity)]
  have hi (h : ℝ → ℝ) (hc : Continuous h) :
      IntervalIntegrable (fun θ => h (z*Real.cos θ)) volume 0 (2*Real.pi) :=
    (hc.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  apply (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => f (z*Real.cos θ)-g (z*Real.cos θ)) (a := 0) (b := 2*Real.pi) (C := ε)
    (fun θ _ => by
      rw [Real.norm_eq_abs]
      apply hfg
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hz)
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using h

private theorem angularPrimitive_abs_sub_le {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {z D ε : ℝ} (hz : |z| ≤ D)
    (hfg : ∀ x, |x| ≤ D → |f x-g x| ≤ ε) :
    |angularPrimitive f z - angularPrimitive g z| ≤ ε * Real.pi / 2 := by
  have hi (h : ℝ → ℝ) (hc : Continuous h) :
      IntervalIntegrable (fun θ => cosineAngularAverage h (z*Real.sin θ)*Real.sin θ)
        volume 0 Real.pi :=
    (((cosineAngularAverage_continuous hc).comp
      (continuous_const.mul Real.continuous_sin)).mul Real.continuous_sin).intervalIntegrable _ _
  unfold angularPrimitive
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => cosineAngularAverage f (z*Real.sin θ)*Real.sin θ -
      cosineAngularAverage g (z*Real.sin θ)*Real.sin θ) (a := 0) (b := Real.pi) (C := ε)
    (fun θ _ => by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      apply cosineAngularAverage_abs_sub_le hf hg _ hfg
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hz)
  simpa [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le] using h

/-- The twice-averaged angular transform is the primitive of the original
even profile. Density of polynomials in the squared argument extends the
identity from the exact sine and cosine moments. -/
private theorem angularPrimitive_eq_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (heven : Function.Even f) {z : ℝ} (hz : |z| ≤ 1) :
    angularPrimitive f z = ∫ v in (0 : ℝ)..1, f (z*v) := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η / (Real.pi / 2 + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => f (Real.sqrt x))
    (hf.comp Real.continuous_sqrt).continuousOn ε hε
  let g (x : ℝ) := p.eval (x^2)
  have hg : Continuous g := p.continuous.comp (continuous_id.pow 2)
  have hfg (x : ℝ) (hx : |x| ≤ 1) : |f x-g x| ≤ ε := by
    have hx' : x^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]⟩
    have hh := hp (x^2) hx'
    rw [Real.sqrt_sq_eq_abs] at hh
    have he : f |x| = f x := by
      by_cases hx₀ : 0 ≤ x
      · rw [abs_of_nonneg hx₀]
      · rw [abs_of_neg (lt_of_not_ge hx₀), heven]
    simpa only [g, he, abs_sub_comm] using hh.le
  have hR :
      |(∫ v in (0 : ℝ)..1, g (z*v)) - ∫ v in (0 : ℝ)..1, f (z*v)| ≤ ε := by
    have hi (h : ℝ → ℝ) (hc : Continuous h) :
        IntervalIntegrable (fun v => h (z*v)) volume 0 1 :=
      (hc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hi g hg) (hi f hf)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v => g (z*v)-f (z*v)) (a := 0) (b := 1) (C := ε) (fun v hv => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        apply hfg
        rw [abs_mul]
        have hv' : v ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hv
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (by simpa [abs_of_nonneg hv'.1.le] using hv'.2)).trans hz)
    simpa [Real.norm_eq_abs] using h
  calc
    _ ≤ |angularPrimitive f z - angularPrimitive g z| +
        |(∫ v in (0 : ℝ)..1, g (z*v)) - ∫ v in (0 : ℝ)..1, f (z*v)| := by
      have hG : angularPrimitive g z = ∫ v in (0 : ℝ)..1, g (z*v) := angularPrimitive_polynomial p z
      rw [← hG]
      exact abs_sub_le _ _ _
    _ ≤ ε * Real.pi / 2 + ε := add_le_add (angularPrimitive_abs_sub_le hf hg hz hfg) hR
    _ = 0 + η := by dsimp [ε]; field_simp; ring

/-- Vanishing of the angular average on the positive unit interval is
equivalent to an even continuous profile's cosine gap. -/
theorem cosineAngularAverage_gap_iff {f : ℝ → ℝ} (hf : Continuous f) (heven : Function.Even f) :
    (∀ u ∈ Icc (0 : ℝ) 1, cosineAngularAverage f u = 0) ↔
      ∀ s ∈ Icc (-1 : ℝ) 1, f s = 0 := by
  constructor
  · intro hgap
    have hprim (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : (∫ s in (0 : ℝ)..z, f s) = 0 := by
      have ha : angularPrimitive f z = 0 := by
        unfold angularPrimitive
        have h : (∫ θ in (0 : ℝ)..Real.pi, cosineAngularAverage f (z*Real.sin θ)*Real.sin θ) =
            ∫ θ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro θ hθ
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          change cosineAngularAverage f (z * Real.sin θ) * Real.sin θ = 0
          rw [hgap _ ⟨mul_nonneg hz.1 (Real.sin_nonneg_of_mem_Icc hθ),
            (mul_le_of_le_one_right hz.1 (Real.sin_le_one _)).trans hz.2⟩, zero_mul]
        rw [h, intervalIntegral.integral_zero, zero_div]
      calc
        _ = z * ∫ v in (0 : ℝ)..1, f (z*v) := by
          simpa only [mul_zero, mul_one] using
            (intervalIntegral.mul_integral_comp_mul_left (f := f) (a := 0) (b := 1) z).symm
        _ = _ := by
          rw [← angularPrimitive_eq_of_even hf heven (by simpa [abs_of_nonneg hz.1] using hz.2),
            ha, mul_zero]
    have hinner : EqOn f (fun _ => 0) (Ioo (0 : ℝ) 1) := by
      intro s hs
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 s) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
      have he : (fun x : ℝ => ∫ v in (0 : ℝ)..x, f v) =ᶠ[nhds s] (fun _ => 0) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun z hz => hprim z ⟨hz.1.le,hz.2.le⟩
      exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const s 0)
    have hclosed : EqOn f (fun _ => 0) (Icc (0 : ℝ) 1) := by
      rw [← closure_Ioo zero_ne_one]
      exact Set.EqOn.closure hinner hf continuous_const
    intro s hs
    by_cases hs₀ : 0 ≤ s
    · exact hclosed (x := s) ⟨hs₀,hs.2⟩
    · rw [← heven s]
      exact hclosed (x := -s) ⟨by linarith, by linarith [hs.1]⟩
  · intro hg u hu
    exact cosineAngularAverage_zero hg (by simpa [abs_of_nonneg hu.1] using hu.2)

/-- The gap equivalence in the original spectral coordinate `t = u²`. -/
theorem cosineAngularAverage_spectral_gap_iff {f : ℝ → ℝ}
    (hf : Continuous f) (heven : Function.Even f) :
    (∀ t ∈ Icc (0 : ℝ) 1, cosineAngularAverage f (Real.sqrt t) = 0) ↔
      ∀ s ∈ Icc (-1 : ℝ) 1, f s = 0 := by
  rw [← cosineAngularAverage_gap_iff hf heven]
  constructor
  · intro h u hu
    have hm : u^2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg u, by simpa using pow_le_pow_left₀ hu.1 hu.2 2⟩
    simpa only [Real.sqrt_sq hu.1] using h (u^2) hm
  · intro h t ht
    exact h _ ⟨Real.sqrt_nonneg t, by simpa using Real.sqrt_le_sqrt ht.2⟩

private noncomputable def cosineMeasureProfile (μ : Measure ℝ≥0) (s : ℝ) : ℝ :=
  ∫ y, Real.cos (2*s*Real.sqrt (y : ℝ)) ∂μ

private theorem cosineMeasureProfile_continuous (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Continuous (cosineMeasureProfile μ) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall fun v => (by fun_prop :
      Continuous (fun y : ℝ≥0 => Real.cos (2*v*Real.sqrt (y : ℝ)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v =>
      Filter.Eventually.of_forall fun y => Real.abs_cos_le_one _
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y => (by fun_prop :
      Continuous (fun v : ℝ => Real.cos (2*v*Real.sqrt (y : ℝ)))).continuousAt

private theorem cosineMeasureProfile_even (μ : Measure ℝ≥0) :
    Function.Even (cosineMeasureProfile μ) := by
  intro v
  simp only [cosineMeasureProfile, mul_neg, neg_mul, Real.cos_neg]

private theorem cosineMeasureProfile_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s : ℝ) :
    |cosineMeasureProfile μ s| ≤ μ.real univ := by
  simpa only [cosineMeasureProfile, one_mul, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
      (f := fun y : ℝ≥0 => Real.cos (2*s*Real.sqrt (y : ℝ)))
      (Filter.Eventually.of_forall fun y => Real.abs_cos_le_one _)

private theorem cosineMeasureProfile_angular (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (u : ℝ) :
    cosineAngularAverage (cosineMeasureProfile μ) u =
      ∫ y, ((∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*u*Real.sqrt (y : ℝ)*Real.cos θ)) /
        (2*Real.pi)) ∂μ := by
  let a : ℝ := 2*Real.pi
  let ν : Measure ℝ := volume.restrict (Ioc 0 a)
  let F (p : ℝ × ℝ≥0) : ℝ := Real.cos (2*(u*Real.cos p.1)*Real.sqrt (p.2 : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hF : Integrable F (ν.prod μ) := by
    have hcont : Continuous F := by dsimp [F]; fun_prop
    exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => Real.abs_cos_le_one _)
  calc
    _ = (∫ θ, (∫ y, F (θ,y) ∂μ) ∂ν) / a := by
      exact congrArg (fun z => z / a)
        (intervalIntegral.integral_of_le (f := fun θ => cosineMeasureProfile μ (u*Real.cos θ)) ha)
    _ = (∫ y, (∫ θ, F (θ,y) ∂ν) ∂μ) / a :=
      congrArg (fun z => z / a) ((integral_prod F hF).symm.trans (integral_prod_symm F hF))
    _ = ∫ y, ((∫ θ, F (θ,y) ∂ν) / a) ∂μ := (integral_div _ _).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      apply congrArg (fun z => z / a)
      rw [intervalIntegral.integral_of_le ha]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun θ => congrArg Real.cos (by dsimp only [F]; ring)

/-- The even cosine transform evaluated via the symmetrized radius
`r = ±2√y`, with the integral over the two Jordan parts. -/
noncomputable def signedCosineProfile (σ : SignedMeasure ℝ≥0) (s : ℝ) : ℝ :=
  cosineMeasureProfile σ.toJordanDecomposition.posPart s -
    cosineMeasureProfile σ.toJordanDecomposition.negPart s

theorem signedCosineProfile_continuous (σ : SignedMeasure ℝ≥0) :
    Continuous (signedCosineProfile σ) :=
  (cosineMeasureProfile_continuous _).sub (cosineMeasureProfile_continuous _)

theorem signedCosineProfile_even (σ : SignedMeasure ℝ≥0) :
    Function.Even (signedCosineProfile σ) := fun s =>
  congrArg₂ Sub.sub (cosineMeasureProfile_even _ s) (cosineMeasureProfile_even _ s)

theorem signedCosineProfile_bound (σ : SignedMeasure ℝ≥0) (s : ℝ) :
    |signedCosineProfile σ s| ≤
      σ.toJordanDecomposition.posPart.real univ + σ.toJordanDecomposition.negPart.real univ :=
  (abs_sub _ _).trans (add_le_add (cosineMeasureProfile_bound _ _) (cosineMeasureProfile_bound _ _))

/-- Fubini identifies the exact angular Bessel transform of the finite signed
witness with the circular average of its even cosine profile. -/
theorem signedCosineProfile_angular (σ : SignedMeasure ℝ≥0) (u : ℝ) :
    cosineAngularAverage (signedCosineProfile σ) u =
      (∫ y, ((∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*u*Real.sqrt (y : ℝ)*Real.cos θ)) /
        (2*Real.pi)) ∂σ.toJordanDecomposition.posPart) -
      (∫ y, ((∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*u*Real.sqrt (y : ℝ)*Real.cos θ)) /
        (2*Real.pi)) ∂σ.toJordanDecomposition.negPart) := by
  rw [← cosineMeasureProfile_angular, ← cosineMeasureProfile_angular]
  have hi (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
      IntervalIntegrable (fun θ => cosineMeasureProfile μ (u * Real.cos θ)) volume 0 (2*Real.pi) := by
    have hc : Continuous (fun θ => u * Real.cos θ) := continuous_const.mul Real.continuous_cos
    exact ((cosineMeasureProfile_continuous μ).comp hc).intervalIntegrable _ _
  simp only [cosineAngularAverage, signedCosineProfile, intervalIntegral.integral_sub (hi _) (hi _),
    sub_div]

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
