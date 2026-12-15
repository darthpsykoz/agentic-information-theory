import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPolynomial
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Poisson summation for the actual Fejér window in unit-period coordinates. -/

open Complex Filter MeasureTheory Real Set
open scoped FourierTransform Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def triangle (v : ℝ) : ℂ := (bernsteinGridHat 0 v : ℝ)

@[fun_prop] private theorem triangle_continuous : Continuous triangle := by
  unfold triangle bernsteinGridHat
  fun_prop

private theorem triangle_zero {v : ℝ} (hv : 1 ≤ |v|) : triangle v = 0 := by
  simp [triangle,bernsteinGridHat,hv]

private theorem triangle_integrable : Integrable triangle := by
  refine triangle_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_)
  intro v hv
  by_contra hh
  apply hv
  exact triangle_zero (le_of_not_gt (fun h => hh (abs_le.mp h.le)))

/-- The manuscript's window in unit-period coordinates. -/
noncomputable def bernsteinUnitFejer (x : ℝ) : ℂ := (bernsteinFejerWindow (2*π*x) : ℝ)

private theorem bernsteinUnitFejer_continuous : Continuous bernsteinUnitFejer := by
  unfold bernsteinUnitFejer
  fun_prop

private theorem bernsteinUnitFejer_norm_le_one (x : ℝ) : ‖bernsteinUnitFejer x‖ ≤ 1 := by
  have h := bernsteinFejerWindow_mem_Icc (2*π*x)
  simpa [bernsteinUnitFejer,abs_of_nonneg h.1] using h.2

private theorem bernsteinUnitFejer_norm_le_inv_sq {x : ℝ} (hx : x ≠ 0) :
    ‖bernsteinUnitFejer x‖ ≤ 1/x^2 := by
  have hx' : 2*π*x ≠ 0 := mul_ne_zero (by positivity : 2*π ≠ 0) hx
  have hp : 1 ≤ π := by linarith [Real.pi_gt_three]
  have h1 := bernsteinFejerWindow_mem_Icc (2*π*x)
  unfold bernsteinUnitFejer
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1.1, bernsteinFejerWindow_eq,
    ite_eq_right hx']
  calc
    _ ≤ 4/(2*π*x)^2 := div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (2*π*x)]) (sq_nonneg _)
    _ = 1/(π^2*x^2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hx)
      (le_mul_of_one_le_left (sq_nonneg x) (by nlinarith only [hp, Real.pi_pos]))

private theorem bernsteinUnitFejer_integrable : Integrable bernsteinUnitFejer := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' bernsteinUnitFejer_continuous.aestronglyMeasurable
  filter_upwards with x
  change ‖bernsteinUnitFejer x‖ ≤ 2*(1+x^2)⁻¹
  rw [← div_eq_mul_inv]
  by_cases hx : x^2 ≤ 1
  · exact (bernsteinUnitFejer_norm_le_one x).trans
      ((le_div_iff₀ (by positivity : 0 < 1+x^2)).2 (by linarith))
  · have hx₀ : x ≠ 0 := by intro h; simp [h] at hx
    exact (bernsteinUnitFejer_norm_le_inv_sq hx₀).trans
      ((div_le_div_iff₀ (sq_pos_of_ne_zero hx₀) (by positivity : 0 < 1+x^2)).2 (by linarith))

private theorem bernsteinUnitFejer_eq_inverse : 𝓕⁻ triangle = bernsteinUnitFejer := by
  funext x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  let f (v : ℝ) := Complex.exp ((v*(2*π*x) : ℝ)*Complex.I)*triangle v
  have eqf : (fun v : ℝ => Complex.exp (↑(-2*π*v*(-x))*Complex.I) • triangle v) = f := by
    funext v
    simp only [f, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [eqf, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (-1 : ℝ) 1) (fun v hv => by
      have h : 1 ≤ |v| := le_of_not_gt (fun h => hv ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
      simp [f,triangle_zero h])]
  have hf : IntervalIntegrable f volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  apply Complex.ext
  · have h := integral_re (hf.1)
    change (∫ v in Ioc (-1 : ℝ) 1, (f v).re) = (∫ v in Ioc (-1 : ℝ) 1, f v).re at h
    rw [← h, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change (∫ v in (-1 : ℝ)..1, (f v).re) = bernsteinFejerWindow (2*π*x)
    unfold bernsteinFejerWindow
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have haa : |v| ≤ 1 := abs_le.mpr hv
    change (Complex.exp (↑(v*(2*π*x))*Complex.I)*triangle v).re = _
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp only [triangle,bernsteinGridHat,sub_zero,max_eq_left (sub_nonneg.mpr haa),
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero, mul_comm (Real.cos _)]
  · have h := integral_im (hf.1)
    change (∫ v in Ioc (-1 : ℝ) 1, (f v).im) = (∫ v in Ioc (-1 : ℝ) 1, f v).im at h
    rw [← h, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change (∫ v in (-1 : ℝ)..1, (f v).im) = 0
    have hfim (v : ℝ) : (f v).im = Real.sin (v*(2*π*x))*max (1-|v|) 0 := by
      change (Complex.exp (↑(v*(2*π*x))*Complex.I)*triangle v).im = _
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im]
      simp only [triangle,bernsteinGridHat,sub_zero,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    have he : Function.Odd (fun v => (f v).im) := by
      intro v
      change (f (-v)).im = -(f v).im
      rw [hfim,hfim,neg_mul,Real.sin_neg,abs_neg,neg_mul]
    have hh := intervalIntegral.integral_comp_neg (f := fun v => (f v).im)
      (a := (-1 : ℝ)) (b := 1)
    simp only [show ∀ v, (f (-v)).im = -(f v).im from he, neg_neg, intervalIntegral.integral_neg] at hh
    linarith

/-- The normalized Fourier transform of the Fejér window is the actual triangular hat. -/
theorem bernsteinUnitFejer_fourier : 𝓕 bernsteinUnitFejer = triangle := by
  have h : 𝓕 triangle = bernsteinUnitFejer ∘ Neg.neg := by
    funext x
    change 𝓕 triangle x = bernsteinUnitFejer (-x)
    rw [← bernsteinUnitFejer_eq_inverse, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hi : Integrable (𝓕 triangle) := by
    rw [h]
    exact bernsteinUnitFejer_integrable.comp_neg
  rw [← bernsteinUnitFejer_eq_inverse]
  exact triangle_continuous.fourier_fourierInv_eq triangle_integrable hi

private noncomputable def fejerModulated (α x : ℝ) : ℂ :=
  bernsteinUnitFejer x*Complex.exp ((2*π*x*α : ℝ)*Complex.I)

private theorem fejerModulated_continuous (α : ℝ) : Continuous (fejerModulated α) := by
  unfold fejerModulated
  exact bernsteinUnitFejer_continuous.mul (by fun_prop)

private theorem fejerModulated_fourier (α x : ℝ) :
    𝓕 (fejerModulated α) x = triangle (x-α) := by
  rw [← congrFun bernsteinUnitFejer_fourier (x-α)]
  simp only [Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  simp only [fejerModulated, smul_eq_mul]
  calc
    _ = (Complex.exp (↑(x*(-2*π)*v)*Complex.I) *
        Complex.exp (↑(2*π*v*α)*Complex.I))*bernsteinUnitFejer v := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

private theorem fejerModulated_decay (α : ℝ) :
    fejerModulated α =O[cocompact ℝ] (fun x => |x| ^ (-(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx₀ : x ≠ 0 := by simpa using hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.rpow_neg (abs_nonneg _), Real.rpow_ofNat, sq_abs, ← one_div, fejerModulated,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact bernsteinUnitFejer_norm_le_inv_sq hx₀

private theorem summable_triangle_shift (α : ℝ) : Summable (fun n : ℤ => triangle ((n : ℝ)-α)) := by
  apply summable_of_hasFiniteSupport
  apply (finite_Icc (⌊α-1⌋ : ℤ) ⌈α+1⌉).subset
  intro n hn
  by_contra h
  apply hn
  apply triangle_zero
  rw [mem_Icc, not_and_or] at h
  rcases h with h | h
  · have h' : (n : ℝ) < (⌊α-1⌋ : ℤ) := by exact_mod_cast not_le.mp h
    have hf := Int.floor_le (α-1)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h' : ((⌈α+1⌉ : ℤ) : ℝ) < n := by exact_mod_cast not_le.mp h
    have hc := Int.le_ceil (α+1)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The exact modulated Fejér periodization, including noninteger shifts of frequency. -/
theorem bernsteinFejer_modulated_periodization (α x : ℝ) :
    (∑' m : ℤ, fejerModulated α (x+m)) =
      ∑' n : ℤ, triangle ((n : ℝ)-α)*Complex.exp ((2*π*x*n : ℝ)*Complex.I) := by
  have hS : Summable (fun n : ℤ => 𝓕 (fejerModulated α) (n : ℝ)) := by
    simp_rw [fejerModulated_fourier]
    exact summable_triangle_shift α
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (fejerModulated_continuous α) (by norm_num : (1 : ℝ) < 2) (fejerModulated_decay α) hS]
  congr 1
  funext n
  rw [fejerModulated_fourier, fourier_coe_apply]
  congr 2
  push_cast
  norm_num
  ring

/-- The real unit-period Fejér weights have total mass exactly one at every point. -/
theorem bernsteinFejer_periodization_mass (x : ℝ) :
    (∑' m : ℤ, bernsteinFejerWindow (2*π*(x+m))) = 1 := by
  have h := bernsteinFejer_modulated_periodization 0 x
  have hz (n : ℤ) (hn : n ∉ ({0} : Finset ℤ)) :
      triangle ((n : ℝ)-(0 : ℝ))*Complex.exp ((2*π*x*n : ℝ)*Complex.I) = 0 := by
    rw [triangle_zero, zero_mul]
    have hn' : n ≠ 0 := by simpa using hn
    have ha : 1 ≤ |n| := Int.one_le_abs hn'
    simpa using (show (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) by exact_mod_cast ha)
  rw [tsum_eq_sum hz] at h
  simp only [fejerModulated, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, bernsteinUnitFejer,
    Finset.sum_singleton, Int.cast_zero, sub_zero] at h
  have hh : (∑' m : ℤ, (↑(bernsteinFejerWindow (2*π*(x+m))) : ℂ)) = 1 := by
    simpa [triangle,bernsteinGridHat] using h
  rw [← Complex.ofReal_tsum] at hh
  exact_mod_cast hh

/-- Absolute summability of the positive Fejér weights at every translate. -/
theorem summable_bernsteinFejer_periodization (x : ℝ) :
    Summable (fun m : ℤ => bernsteinFejerWindow (2*π*(x+m))) := by
  by_contra hn
  have h := bernsteinFejer_periodization_mass x
  rw [tsum_eq_zero_of_not_summable hn] at h
  norm_num at h

/-- Real-part form of the modulated Fejér periodization. -/
theorem bernsteinFejer_cos_periodization (α x : ℝ) :
    (∑' m : ℤ, bernsteinFejerWindow (2*π*(x+m))*Real.cos (2*π*(x+m)*α)) =
      ∑' n : ℤ, bernsteinGridHat (n : ℝ) α*Real.cos (2*π*x*n) := by
  have h₀ : Summable (fun m : ℤ => fejerModulated α (x+m)) := by
    apply (summable_bernsteinFejer_periodization x).of_norm_bounded
    intro m
    have hn := (bernsteinFejerWindow_mem_Icc (2*π*(x+m))).1
    rw [fejerModulated, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, bernsteinUnitFejer,
      Complex.norm_real, Real.norm_of_nonneg hn]
  have h₁ : Summable (fun n : ℤ => triangle ((n : ℝ)-α)*Complex.exp ((2*π*x*n : ℝ)*Complex.I)) := by
    apply (summable_triangle_shift α).norm.of_norm_bounded
    intro n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := congrArg Complex.reCLM (bernsteinFejer_modulated_periodization α x)
  rw [Complex.reCLM.map_tsum h₀, Complex.reCLM.map_tsum h₁] at h
  have e₀ (m : ℤ) : Complex.reCLM (fejerModulated α (x+m)) =
      bernsteinFejerWindow (2*π*(x+m))*Real.cos (2*π*(x+m)*α) := by
    change (fejerModulated α (x+m)).re = _
    rw [fejerModulated, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp only [bernsteinUnitFejer, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have e₁ (n : ℤ) : Complex.reCLM (triangle ((n : ℝ)-α)*Complex.exp ((2*π*x*n : ℝ)*Complex.I)) =
      bernsteinGridHat (n : ℝ) α*Real.cos (2*π*x*n) := by
    change (triangle ((n : ℝ)-α)*Complex.exp ((2*π*x*n : ℝ)*Complex.I)).re = _
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp only [triangle,bernsteinGridHat,sub_zero,abs_sub_comm (n : ℝ) α,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simpa only [e₀,e₁] using h

run_cmd do
  for declaration in #[``bernsteinUnitFejer, ``bernsteinUnitFejer_fourier, ``bernsteinFejer_modulated_periodization,
      ``bernsteinFejer_periodization_mass, ``bernsteinFejer_cos_periodization] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
