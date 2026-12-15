import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! Exact endpoint cancellation and decay for the rational lower certificates. -/

open Function MeasureTheory Polynomial Real Set

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The polynomial piece of a rational spectrum in the lower procedure. -/
noncomputable def computableSpectrumPolynomial (l u : ℚ) (q : ℚ[X]) : ℚ[X] :=
  (X-C l)^6*(X-C u)^6*q

/-- The printed inverse cosine integral of the positive-frequency spectrum. -/
noncomputable def computableSpectrumInverse (l u : ℚ) (q : ℚ[X]) (r : ℝ) : ℝ :=
  (∫ s in (l : ℝ)..(u : ℝ), ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s*cos (s*r))/π

private theorem iteratedDerivative_eval_eq_zero_of_power_dvd {p : ℝ[X]} {x : ℝ} {j : ℕ}
    (h : (X-C x)^6 ∣ p) (hj : j < 6) :
    ((derivative^[j]) p).eval x = 0 := by
  have h' : (X-C x)^(6-j) ∣ (derivative^[j]) p := pow_sub_dvd_iterate_derivative_of_pow_dvd j h
  have hd : X-C x ∣ (X-C x)^(6-j) := dvd_pow_self _ (by omega)
  exact dvd_iff_isRoot.mp (hd.trans h')

private theorem computableSpectrum_endpoints (l u : ℚ) (q : ℚ[X]) {j : ℕ} (hj : j < 6) :
    let p := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)
    ((derivative^[j]) p).eval (l : ℝ) = 0 ∧ ((derivative^[j]) p).eval (u : ℝ) = 0 := by
  intro p
  have hp : p = (X-C (l : ℝ))^6*(X-C (u : ℝ))^6*q.map (Rat.castHom ℝ) := by
    simp [p,computableSpectrumPolynomial]
  constructor
  · apply iteratedDerivative_eval_eq_zero_of_power_dvd _ hj
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · apply iteratedDerivative_eval_eq_zero_of_power_dvd _ hj
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem integral_cos_poly_step {a b r : ℝ} (hr : r ≠ 0) (p : ℝ[X])
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    (∫ s in a..b, p.eval s*cos (s*r)) =
      -r⁻¹*(∫ s in a..b, p.derivative.eval s*sin (s*r)) := by
  let v (s : ℝ) := sin (s*r)/r
  have hv : Continuous v := by unfold v; fun_prop
  have hd (s : ℝ) : HasDerivAt v (cos (s*r)) s := by
    have h := ((hasDerivAt_id s).mul_const r).sin.div_const r
    convert h using 1
    · rfl
    · change cos (s*r) = cos (s*r)*(1*r)/r
      field_simp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := p.eval) (v := v) (u' := p.derivative.eval) (v' := fun s => cos (s*r))
    (a := a) (b := b) p.continuous.continuousOn hv.continuousOn
    (fun s _ => p.hasDerivAt s) (fun s _ => hd s)
    (p.derivative.continuous.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => cos (s*r))).intervalIntegrable _ _)
  rw [h,ha,hb,zero_mul,zero_mul,sub_self,zero_sub]
  have he : (fun s : ℝ => p.derivative.eval s*v s) =
      fun s => r⁻¹*(p.derivative.eval s*sin (s*r)) := by
    funext s
    unfold v
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

private theorem integral_sin_poly_step {a b r : ℝ} (hr : r ≠ 0) (p : ℝ[X])
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    (∫ s in a..b, p.eval s*sin (s*r)) =
      r⁻¹*(∫ s in a..b, p.derivative.eval s*cos (s*r)) := by
  let v (s : ℝ) := -cos (s*r)/r
  have hv : Continuous v := by unfold v; fun_prop
  have hd (s : ℝ) : HasDerivAt v (sin (s*r)) s := by
    have h := (((hasDerivAt_id s).mul_const r).cos.neg).div_const r
    convert h using 1
    · rfl
    · change sin (s*r) = -(-sin (s*r)*(1*r))/r
      field_simp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := p.eval) (v := v) (u' := p.derivative.eval) (v' := fun s => sin (s*r))
    (a := a) (b := b) p.continuous.continuousOn hv.continuousOn
    (fun s _ => p.hasDerivAt s) (fun s _ => hd s)
    (p.derivative.continuous.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => sin (s*r))).intervalIntegrable _ _)
  rw [h,ha,hb,zero_mul,zero_mul,sub_self,zero_sub]
  have he : (fun s : ℝ => p.derivative.eval s*v s) =
      fun s => -r⁻¹*(p.derivative.eval s*cos (s*r)) := by
    funext s
    unfold v
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

/-- Six integrations by parts with the actual rational piece and its vanishing endpoints. -/
theorem computableSpectrumInverse_six_derivatives (l u : ℚ) (q : ℚ[X]) {r : ℝ} (hr : r ≠ 0) :
    computableSpectrumInverse l u q r =
      let p := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ);
      -((∫ s in (l : ℝ)..(u : ℝ), ((derivative^[6]) p).eval s*cos (s*r))/(π*r^6)) := by
  let p := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)
  let C (j : ℕ) := ∫ s in (l : ℝ)..(u : ℝ), ((derivative^[j]) p).eval s*cos (s*r)
  have hpair (j : ℕ) (hj : j+1 < 6) : C j = -r⁻¹*(r⁻¹*C (j+2)) := by
    have h0 : j < 6 := by omega
    obtain ⟨hl₀,hu₀⟩ := computableSpectrum_endpoints l u q h0
    obtain ⟨hl₁,hu₁⟩ := computableSpectrum_endpoints l u q hj
    have h := integral_cos_poly_step hr ((derivative^[j]) p) hl₀ hu₀
    have h' := integral_sin_poly_step hr ((derivative^[j+1]) p) hl₁ hu₁
    have he₁ : (derivative^[j+1]) p = derivative ((derivative^[j]) p) :=
      Function.iterate_succ_apply' derivative j p
    have he₂ : (derivative^[j+2]) p = derivative ((derivative^[j+1]) p) :=
      Function.iterate_succ_apply' derivative (j+1) p
    unfold C
    rw [h,← he₁,h',← he₂]
  change C 0/π = -(C 6/(π*r^6))
  rw [hpair 0 (by decide),hpair 2 (by decide), hpair 4 (by decide)]
  field_simp

/-- A rational bound for polynomial values over a fixed rational radius. -/
def polynomialCoefficientMajorant (p : ℚ[X]) (B : ℚ) : ℚ :=
  p.sum (fun n c => |c| * B^n)

theorem norm_rationalPolynomial_eval_le_majorant (p : ℚ[X]) {B : ℚ}
    {x : ℝ} (hx : |x| ≤ (B : ℝ)) :
    |(p.map (Rat.castHom ℝ)).eval x| ≤ (polynomialCoefficientMajorant p B : ℝ) := by
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum]
  unfold polynomialCoefficientMajorant Polynomial.sum
  push_cast [Rat.cast_sum]
  calc
    _ ≤ ∑ i ∈ p.support, |(p.coeff i : ℝ)*x^i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)

private theorem intervalIntegral_poly_cos_abs_le {a b M r : ℝ} (hab : a ≤ b)
    (p : ℝ[X]) (hp : ∀ s ∈ Icc a b, |p.eval s| ≤ M) :
    |∫ s in a..b, p.eval s*cos (s*r)| ≤ (b-a)*M := by
  have hc : Continuous (fun s => p.eval s*cos (s*r)) := p.continuous.mul (by fun_prop)
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hfI : IntervalIntegrable (fun s => |p.eval s*cos (s*r)|) volume a b :=
    hc.abs.intervalIntegrable _ _
  have hgI : IntervalIntegrable (fun _ : ℝ => M) volume a b := continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab hfI hgI (fun s hs => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hp s hs))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

/-- Explicit sixth-power decay using only the rational coefficients and endpoints. -/
theorem computableSpectrumInverse_abs_le_sixth {l u : ℚ} (hlu : l ≤ u) (q : ℚ[X])
    {r : ℝ} (hr : r ≠ 0) :
    |computableSpectrumInverse l u q r| ≤
      ((u : ℝ)-(l : ℝ))*
        (polynomialCoefficientMajorant ((derivative^[6]) (computableSpectrumPolynomial l u q))
          (max |l| |u|) : ℝ)/(π*|r|^6) := by
  classical
  let p := computableSpectrumPolynomial l u q
  let B := max |l| |u|
  let K := polynomialCoefficientMajorant ((derivative^[6]) p) B
  have hab : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlu
  have hpoly (s : ℝ) (hs : s ∈ Icc (l : ℝ) (u : ℝ)) :
      |(((derivative^[6]) p).map (Rat.castHom ℝ)).eval s| ≤ (K : ℝ) := by
    apply norm_rationalPolynomial_eval_le_majorant _
    have hBl : |(l : ℝ)| ≤ (B : ℝ) := by exact_mod_cast (le_max_left |l| |u|)
    have hBu : |(u : ℝ)| ≤ (B : ℝ) := by exact_mod_cast (le_max_right |l| |u|)
    exact abs_le.mpr ⟨(abs_le.mp hBl).1.trans hs.1,hs.2.trans (abs_le.mp hBu).2⟩
  rw [computableSpectrumInverse_six_derivatives l u q hr]
  change |-((∫ s in (l : ℝ)..(u : ℝ), ((derivative^[6]) (p.map (Rat.castHom ℝ))).eval s*cos (s*r))/
    (π*r^6))| ≤ _
  have he : (derivative^[6]) (p.map (Rat.castHom ℝ)) = ((derivative^[6]) p).map (Rat.castHom ℝ) := by
    exact Polynomial.iterate_derivative_map p (Rat.castHom ℝ) 6
  rw [he,abs_neg,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_pow]
  exact div_le_div_of_nonneg_right
    (intervalIntegral_poly_cos_abs_le hab _ hpoly) (by positivity)

private theorem computableSpectrumInverse_continuous (l u : ℚ) (q : ℚ[X]) :
    Continuous (computableSpectrumInverse l u q) := by
  unfold computableSpectrumInverse
  have hp := (((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ))).continuous
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun v : ℝ × ℝ =>
    ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval v.2*cos (v.2*v.1))
  exact (hp.comp continuous_snd).mul (by fun_prop)

/-- Both inverse-transform tail estimates used when certifying total variation and second moment. -/
theorem computableSpectrumInverse_tail {l u : ℚ} (hlu : l ≤ u) (q : ℚ[X])
    {R : ℝ} (hR : 0 < R) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    let C := ((u : ℝ)-(l : ℝ))*
      (polynomialCoefficientMajorant ((derivative^[6]) (computableSpectrumPolynomial l u q))
        (max |l| |u|) : ℝ)/π
    IntegrableOn (fun r : ℝ => r^j*|computableSpectrumInverse l u q r|) (Ioi R) ∧
      (∫ r in Ioi R, r^j*|computableSpectrumInverse l u q r|) ≤
        C/(((5 : ℝ)-(j : ℝ))*R^(5-j)) := by
  intro C
  let K := polynomialCoefficientMajorant ((derivative^[6]) (computableSpectrumPolynomial l u q))
    (max |l| |u|)
  have hK : 0 ≤ K := by
    unfold K polynomialCoefficientMajorant Polynomial.sum
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg ((abs_nonneg l).trans (le_max_left _ _)) _))
  have hC : 0 ≤ C := by
    have hK' : 0 ≤ (K : ℝ) := by exact_mod_cast hK
    have h2 : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlu
    change 0 ≤ ((u : ℝ)-(l : ℝ))*(K : ℝ)/π
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h2) hK') Real.pi_pos.le
  let F (r : ℝ) := r^j*|computableSpectrumInverse l u q r|
  let a : ℝ := (j : ℝ)-6
  have ha : a < -1 := by rcases hj with rfl | rfl <;> norm_num [a]
  have hI : IntegrableOn (fun r : ℝ => C*r^a) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt ha hR).const_mul _
  have hM : Measurable F :=
    ((continuous_id.pow j).mul (computableSpectrumInverse_continuous l u q).abs).measurable
  have hpoint : ∀ᵐ r ∂volume.restrict (Ioi R), ‖F r‖ ≤ C*r^a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ : 0 < r := hR.trans hr
    have hf : 0 ≤ F r := mul_nonneg (pow_nonneg hr₀.le _) (abs_nonneg _)
    rw [Real.norm_of_nonneg hf]
    have hb := computableSpectrumInverse_abs_le_sixth hlu q hr₀.ne'
    rw [abs_of_pos hr₀] at hb
    have h := mul_le_mul_of_nonneg_left hb (pow_nonneg hr₀.le j)
    have he : r^j*(((u : ℝ)-(l : ℝ))*(K : ℝ)/(π*r^6)) = C*r^a := by
      unfold a C
      rw [Real.rpow_sub hr₀,Real.rpow_natCast,show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      ring
    exact h.trans_eq he
  have hFi : IntegrableOn F (Ioi R) := hI.mono' hM.aestronglyMeasurable hpoint
  refine ⟨hFi,?_⟩
  change (∫ r in Ioi R,F r) ≤ _
  have h := MeasureTheory.integral_mono_ae hFi hI (hpoint.mono fun r hr => (le_abs_self _).trans hr)
  refine h.trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt ha hR]
  rcases hj with rfl | rfl <;> norm_num [a,Real.rpow_neg hR.le,Real.rpow_ofNat] <;> ring

run_cmd do
  for declaration in #[``computableSpectrumPolynomial, ``computableSpectrumInverse,
      ``computableSpectrumInverse_six_derivatives,
      ``norm_rationalPolynomial_eval_le_majorant, ``computableSpectrumInverse_abs_le_sixth, ``computableSpectrumInverse_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
