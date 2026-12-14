import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SmoothWitnesses
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! The Gaussian isometry proof of the uniform ordinary Laguerre bound. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem bargmann_projection_continuous : Continuous radialWitnessProjection :=
  (continuous_norm.pow 2 |>.div_const 4).subtype_mk _

set_option maxHeartbeats 650000 in
private theorem bargmann_radial_moment (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => ‖z‖^(2*k) * Real.exp (-(b*‖z‖^2))) ∧
    (∫ z : ℂ, ‖z‖^(2*k) * Real.exp (-(b*‖z‖^2))) = Real.pi * (k ! : ℝ) / b^(k+1) := by
  let f (y : ℝ≥0) := (4*(y : ℝ))^k * Real.exp (-(4*b*(y : ℝ)))
  let F (y : ℝ) := y^k * Real.exp (-(4*b*y))
  have hfc : Continuous f := by unfold f; fun_prop
  have hPm := bargmann_projection_continuous.measurable
  have hrad (z : ℂ) : f (radialWitnessProjection z) =
      ‖z‖^(2*k) * Real.exp (-(b*‖z‖^2)) := by
    have h₁ : 4 * (radialWitnessProjection z : ℝ) = ‖z‖^2 := by
      change 4 * (‖z‖^2/4) = ‖z‖^2
      ring
    have h₂ : 4*b*(radialWitnessProjection z : ℝ) = b*‖z‖^2 := by
      linear_combination b*h₁
    change (4*(radialWitnessProjection z : ℝ))^k *
      Real.exp (-(4*b*(radialWitnessProjection z : ℝ))) = _
    rw [h₁, h₂, pow_mul]
  have hf (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : f (Real.toNNReal y) = 4^k * F y := by
    have h : 0 < y := hy
    simp only [f, F, Real.coe_toNNReal _ h.le, mul_pow, mul_assoc]
  have hF : IntegrableOn F (Ioi 0) := by
    simpa only [F, Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := 4*b) (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ))
        (by norm_num : 0 < (1 : ℝ)) (by positivity)
  have hFvalue : (∫ y in Ioi 0, F y) = (4*b)⁻¹^(k+1)*(k ! : ℝ) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (k : ℝ)+1) (r := 4*b) (by positivity) (by positivity)
    rw [Real.Gamma_nat_eq_factorial,
      show (k : ℝ)+1 = ((k+1 : ℕ) : ℝ) by norm_num, one_div] at h
    convert h using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
    · rw [Real.rpow_natCast]
  have hπ : 0 < 4*Real.pi := by positivity
  have hFint : Integrable f smoothWitnessHalfLineVolume := by
    unfold smoothWitnessHalfLineVolume
    apply (integrable_map_measure hfc.aestronglyMeasurable
      measurable_real_toNNReal.aemeasurable).mpr
    exact (hF.const_mul (4^k)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (hf y hy).symm)
  refine ⟨?_, ?_⟩
  · have hi : Integrable f ((volume : Measure ℂ).map radialWitnessProjection) := by
      rw [radialWitnessProjection_map_volume]
      exact (integrable_smul_measure (ne_of_gt (ENNReal.ofReal_pos.mpr hπ))
        ENNReal.ofReal_ne_top).mpr hFint
    have hi' : Integrable (f ∘ radialWitnessProjection) (volume : Measure ℂ) :=
      (integrable_map_measure hfc.aestronglyMeasurable hPm.aemeasurable).mp hi
    exact hi'.congr (Filter.Eventually.of_forall hrad)
  · simp_rw [← hrad]
    rw [← integral_map hPm.aemeasurable hfc.aestronglyMeasurable,
      radialWitnessProjection_map_volume, integral_smul_measure, ENNReal.toReal_ofReal hπ.le,
      smul_eq_mul, smoothWitnessHalfLineVolume,
      integral_map measurable_real_toNNReal.aemeasurable hfc.aestronglyMeasurable]
    rw [show (∫ y in Ioi (0 : ℝ), f (Real.toNNReal y)) = ∫ y in Ioi (0 : ℝ), 4^k * F y from
      setIntegral_congr_fun measurableSet_Ioi hf, integral_const_mul, hFvalue]
    rw [inv_pow, mul_pow, pow_succ (4 : ℝ) k]
    field_simp

private noncomputable def bargmannMonomial (p q : ℕ) (z : ℂ) : ℂ :=
  z^p * (star z)^q * (Real.exp (-‖z‖^2) : ℂ)

private theorem bargmann_exp_power_integrable (m : ℕ) (a : ℝ) :
    Integrable (fun z : ℂ => ‖z‖^m * Real.exp (-‖z‖^2) * Real.exp (a*‖z‖)) := by
  have h₁ := (bargmann_radial_moment 0 (b := 1/2) (by norm_num)).1
  have h₂ := (bargmann_radial_moment m (b := 1/2) (by norm_num)).1
  refine ((h₁.add h₂).const_mul (Real.exp (a^2/2))).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun z => by
      have hr : 0 ≤ ‖z‖ := norm_nonneg _
      have hp : ‖z‖^m ≤ 1+‖z‖^(2*m) := by
        rw [mul_comm 2 m, pow_mul]
        nlinarith [sq_nonneg (‖z‖^m-1), pow_nonneg hr m]
      have he : -‖z‖^2 + a*‖z‖ ≤ a^2/2 + -(1/2*‖z‖^2) := by
        nlinarith [sq_nonneg (a-‖z‖)]
      change ‖‖z‖^m * Real.exp (-‖z‖^2) * Real.exp (a*‖z‖)‖ ≤
        Real.exp (a^2/2) * (‖z‖^(2*0)*Real.exp (-(1/2*‖z‖^2)) +
          ‖z‖^(2*m)*Real.exp (-(1/2*‖z‖^2)))
      rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
      simp only [mul_zero, pow_zero, one_mul, ← add_mul]
      calc
        _ ≤ (1+‖z‖^(2*m)) * Real.exp (a^2/2 + -(1/2*‖z‖^2)) :=
          mul_le_mul hp (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring

private theorem bargmannMonomial_integrable (p q : ℕ) :
    Integrable (bargmannMonomial p q) (volume : Measure ℂ) := by
  refine (bargmann_exp_power_integrable (p+q) 0).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact Continuous.aestronglyMeasurable (by unfold bargmannMonomial; fun_prop)
  · rw [bargmannMonomial, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← pow_add, zero_mul,
      Real.exp_zero, mul_one]

private theorem bargmannMonomial_integral_diag (k : ℕ) :
    (∫ z, bargmannMonomial k k z) = (Real.pi * (k ! : ℝ) : ℝ) := by
  have h (z : ℂ) : bargmannMonomial k k z =
      ((‖z‖^(2*k) * Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
    unfold bargmannMonomial
    have hz : z * star z = (‖z‖^2 : ℝ) := by
      rw [mul_comm]
      change (starRingEnd ℂ z)*z = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [← mul_pow, hz, ← Complex.ofReal_pow, ← pow_mul, ← Complex.ofReal_mul]
  simp_rw [h, integral_complex_ofReal]
  simpa only [one_mul, one_pow, div_one] using congrArg Complex.ofReal
    (bargmann_radial_moment k (b := 1) zero_lt_one).2

private theorem bargmannMonomial_integral_offdiag (p q : ℕ) (hpq : p ≠ q) :
    (∫ z, bargmannMonomial p q z) = 0 := by
  let a : ℝ := Real.pi / ((p : ℝ)-(q : ℝ))
  let u := Circle.exp a
  let e := rotation u
  let w : ℂ := u
  have hw : w = Complex.exp ((a : ℂ)*Complex.I) := Circle.coe_exp a
  have hw' : star w = Complex.exp (-((a : ℂ)*Complex.I)) := by
    rw [hw]
    change (starRingEnd ℂ _) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hd : (p : ℂ)-(q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  have hf : w^p * (star w)^q = (-1 : ℂ) := by
    rw [hw', hw, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 2
    dsimp only [a]
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
    ring
  have he (z : ℂ) : bargmannMonomial p q (e z) = -(bargmannMonomial p q z) := by
    have hnorm : ‖e z‖ = ‖z‖ := e.norm_map z
    unfold bargmannMonomial
    rw [hnorm]
    change (w*z)^p * (star (w*z))^q * _ = _
    rw [star_mul, mul_pow, mul_pow]
    calc
      _ = (w^p*(star w)^q) * (z^p*(star z)^q*(Real.exp (-‖z‖^2) : ℂ)) := by ring
      _ = _ := by rw [hf, neg_one_mul]
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (bargmannMonomial p q)
  simp_rw [he, integral_neg] at h
  exact neg_eq_self.mp h

private theorem bargmannMonomial_exp_integral (p q : ℕ) (hpq : p ≤ q) (w : ℝ) :
    (∫ z, bargmannMonomial p q z * Complex.exp ((w : ℂ)*z)) =
      ((w : ℂ)^(q-p) / ((q-p)! : ℂ)) * (Real.pi * (q ! : ℝ) : ℝ) := by
  let F (j : ℕ) (z : ℂ) := bargmannMonomial p q z * (((w : ℂ)*z)^j / (j ! : ℂ))
  let B (j : ℕ) (z : ℂ) := ‖bargmannMonomial p q z‖ * ((|w| * ‖z‖)^j / (j ! : ℝ))
  have hB (z : ℂ) : HasSum (fun j => B j z)
      (‖bargmannMonomial p q z‖ * Real.exp (|w| * ‖z‖)) :=
    by rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (|w| * ‖z‖)).mul_left _
  have hI : Integrable (fun z => ∑' j, B j z) (volume : Measure ℂ) := by
    simp_rw [(hB _).tsum_eq, bargmannMonomial, norm_mul, norm_pow, norm_star,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← pow_add]
    exact bargmann_exp_power_integrable (p+q) |w|
  have hseries : HasSum (fun j => ∫ z, F j z)
      (∫ z, bargmannMonomial p q z * Complex.exp ((w : ℂ)*z)) := by
    refine hasSum_integral_of_dominated_convergence (F := F) B ?_ ?_
      (Filter.Eventually.of_forall fun z => (hB z).summable) hI ?_
    · intro j
      exact Continuous.aestronglyMeasurable (by unfold F bargmannMonomial; fun_prop)
    · intro j
      exact Filter.Eventually.of_forall fun z => by
        change ‖bargmannMonomial p q z * (((w : ℂ)*z)^j / (j ! : ℂ))‖ ≤
          ‖bargmannMonomial p q z‖ * ((|w| * ‖z‖)^j / (j ! : ℝ))
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, le_refl]
    · exact Filter.Eventually.of_forall fun z => by
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp ((w : ℂ)*z)).mul_left _
  have hterm (j : ℕ) :
      (∫ z, F j z) = (w : ℂ)^j / (j ! : ℂ) * ∫ z, bargmannMonomial (p+j) q z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [F]
      rw [bargmannMonomial, bargmannMonomial, mul_pow, pow_add]
      ring
  rw [← hseries.tsum_eq, tsum_eq_single (q-p), hterm, Nat.add_sub_of_le hpq,
    bargmannMonomial_integral_diag q]
  intro j hj
  have hpj : p+j ≠ q := by omega
  rw [hterm, bargmannMonomial_integral_offdiag _ _ hpj, mul_zero]

private theorem bargmannMonomial_exp_integrable (p q : ℕ) (w : ℝ) :
    Integrable (fun z => bargmannMonomial p q z * Complex.exp ((w : ℂ)*z))
      (volume : Measure ℂ) := by
  refine (bargmann_exp_power_integrable (p+q) |w|).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact Continuous.aestronglyMeasurable (by unfold bargmannMonomial; fun_prop)
  · rw [norm_mul]
    have h := Complex.norm_exp_le_exp_norm ((w : ℂ)*z)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
    simp only [bargmannMonomial, norm_mul, norm_pow, norm_star,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← pow_add]

private noncomputable def bargmannOverlap (k : ℕ) (w : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((w : ℂ)*z - (w^2/2 : ℝ)) *
    (z-(w : ℂ))^k * (star z)^k * (Real.exp (-‖z‖^2) : ℂ)

private theorem bargmannOverlap_exact (k : ℕ) (w : ℝ) :
    (∫ z, bargmannOverlap k w z) =
      ((Real.exp (-w^2/2) * ordinaryLaguerre k (w^2) * (Real.pi * (k ! : ℝ)) : ℝ) : ℂ) := by
  let T (j : ℕ) (z : ℂ) :=
    (k.choose j : ℂ) * (-(w : ℂ))^j * (bargmannMonomial (k-j) k z * Complex.exp ((w : ℂ)*z))
  have hT (z : ℂ) : bargmannOverlap k w z =
      (Real.exp (-w^2/2) : ℂ) * ∑ j ∈ Finset.range (k+1), T j z := by
    unfold bargmannOverlap
    rw [sub_eq_add_neg ((w : ℂ)*z), Complex.exp_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, sub_eq_add_neg z, add_comm z, add_pow,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    simp only [neg_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold T bargmannMonomial
    ring
  simp_rw [hT]
  rw [integral_const_mul, integral_finsetSum]
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
    apply congrArg (fun z : ℂ => (↑(Real.exp (-w^2/2)) : ℂ) * z)
    rw [ordinaryLaguerre, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    unfold T
    rw [integral_const_mul, bargmannMonomial_exp_integral _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self hj']
    push_cast
    have hw : (-(w : ℂ))^j * (w : ℂ)^j = (-(w : ℂ)^2)^j := by rw [← mul_pow]; ring
    rw [← hw]
    ring
  · intro j _
    exact (bargmannMonomial_exp_integrable (k-j) k w).const_mul _

private noncomputable def bargmannEnvelope (k : ℕ) (z : ℂ) : ℝ :=
    ‖z‖^k * Real.exp (-‖z‖^2/2)

private theorem bargmannOverlap_norm (k : ℕ) (w : ℝ) (z : ℂ) :
    ‖bargmannOverlap k w z‖ = bargmannEnvelope k z * bargmannEnvelope k (z-(w : ℂ)) := by
  have hz : ‖z-(w : ℂ)‖^2 = ‖z‖^2 - 2*w*z.re + w^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  simp only [bargmannOverlap, bargmannEnvelope, norm_mul, norm_pow, norm_star, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [show ‖z‖^k * Real.exp (-‖z‖^2/2) * (‖z-(w : ℂ)‖^k *
        Real.exp (-‖z-(w : ℂ)‖^2/2)) =
      ‖z-(w : ℂ)‖^k * ‖z‖^k * (Real.exp (-‖z‖^2/2) * Real.exp (-‖z-(w : ℂ)‖^2/2)) by ring]
  rw [show Real.exp (w*z.re-w^2/2) * ‖z-(w : ℂ)‖^k * ‖z‖^k * Real.exp (-‖z‖^2) =
      ‖z-(w : ℂ)‖^k * ‖z‖^k * (Real.exp (w*z.re-w^2/2) * Real.exp (-‖z‖^2)) by ring]
  rw [← Real.exp_add, ← Real.exp_add, hz]
  congr 2
  ring

private theorem bargmannEnvelope_sq_integral (k : ℕ) :
    Integrable (fun z => (bargmannEnvelope k z)^2) (volume : Measure ℂ) ∧
    (∫ z, (bargmannEnvelope k z)^2) = Real.pi*(k ! : ℝ) := by
  have hf (z : ℂ) : (bargmannEnvelope k z)^2 = ‖z‖^(2*k) * Real.exp (-‖z‖^2) := by
    rw [bargmannEnvelope, mul_pow, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ) * (-‖z‖^2/2) = -‖z‖^2 by norm_num; ring]
  simp_rw [hf]
  simpa only [one_mul, one_pow, div_one] using bargmann_radial_moment k (b := 1) zero_lt_one

set_option maxHeartbeats 1500000 in
private theorem bargmannOverlap_integral_norm_le (k : ℕ) (w : ℝ) :
    ‖∫ z, bargmannOverlap k w z‖ ≤ Real.pi * (k ! : ℝ) := by
  let f (z : ℂ) := (bargmannEnvelope k z)^2
  let h (z : ℂ) := z-(w : ℂ)
  have hpres : MeasurePreserving h (volume : Measure ℂ) volume :=
    measurePreserving_sub_right volume (w : ℂ)
  have hf : Integrable f (volume : Measure ℂ) := (bargmannEnvelope_sq_integral k).1
  have hF : (∫ z : ℂ, f z) = Real.pi * (k ! : ℝ) := (bargmannEnvelope_sq_integral k).2
  have hh : Integrable (fun z => f (h z)) (volume : Measure ℂ) :=
    hpres.integrable_comp_of_integrable hf
  have henv : Integrable (fun z => (f z + f (h z))/2) (volume : Measure ℂ) :=
    (hf.add hh).div_const 2
  have hbound (z : ℂ) : ‖bargmannOverlap k w z‖ ≤ (f z + f (h z))/2 := by
    rw [bargmannOverlap_norm]
    change bargmannEnvelope k z * bargmannEnvelope k (z-(w : ℂ)) ≤
      ((bargmannEnvelope k z)^2 + (bargmannEnvelope k (z-(w : ℂ)))^2)/2
    nlinarith [sq_nonneg (bargmannEnvelope k z - bargmannEnvelope k (z-(w : ℂ)))]
  have hI : Integrable (bargmannOverlap k w) (volume : Measure ℂ) := by
    refine henv.mono' ?_ (Filter.Eventually.of_forall hbound)
    exact Continuous.aestronglyMeasurable (by unfold bargmannOverlap; fun_prop)
  have hE : (∫ z : ℂ, f (h z)) = ∫ z : ℂ, f z := integral_sub_right_eq_self f (w : ℂ)
  calc
    _ ≤ ∫ z, ‖bargmannOverlap k w z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (f z + f (h z))/2 := integral_mono hI.norm henv hbound
    _ = ((∫ z : ℂ, f z) + ∫ z : ℂ, f (h z)) / 2 := by
      rw [integral_div]
      exact congrArg (fun x : ℝ => x/2) (integral_add hf hh)
    _ = _ := by rw [hE, hF]; ring

/-- Szegő's exact bound in the normalization of the manuscript, proved by the
Gaussian translation isometry and the diagonal Laguerre matrix coefficient. -/
theorem szegoLaguerreBound : SzegoLaguerreBound := by
  intro k u hu
  let w := Real.sqrt u
  have hw : w^2 = u := Real.sq_sqrt hu
  have hp : 0 < Real.pi * (k ! : ℝ) := by positivity
  apply le_of_mul_le_mul_right ?_ hp
  have h := bargmannOverlap_integral_norm_le k w
  simpa only [bargmannOverlap_exact, hw, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)), one_mul] using h

run_cmd do
  let axioms ← Lean.collectAxioms ``szegoLaguerreBound
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "szegoLaguerreBound depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
