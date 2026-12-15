import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEventContinuity

/-! A normalized wider Gaussian dominates every coherent Gaussian whose
mean is in a given energy ball. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable def gaussianEnvelope {ι : Type*} [Fintype ι] (v : ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 v (x i)

theorem gaussianEnvelope_integrable {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    Integrable (gaussianEnvelope (ι := ι) v) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 v)

theorem gaussianEnvelope_integral {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x, gaussianEnvelope (ι := ι) v x) = 1 := by
  unfold gaussianEnvelope
  rw [volume_pi,integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun _ _ => integral_gaussianPDFReal_eq_one 0 hv)

private theorem gaussianPDFReal_le_envelope (m x : ℝ) {v : ℝ≥0} (hv : 1 ≤ v) :
    gaussianPDFReal m (1/2) x ≤
      Real.sqrt (2*(v : ℝ)) * Real.exp (m^2/(v : ℝ)) * gaussianPDFReal 0 v x := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ : (0 : ℝ) < v := by linarith
  have hsq : x^2 ≤ 2*(x-m)^2 + 2*m^2 := by nlinarith [sq_nonneg (x-2*m)]
  have hscale : (2 : ℝ) ≤ 2*(v : ℝ) := by linarith only [hv']
  have hsq' : x^2 ≤ (2*(v : ℝ))*(x-m)^2 + 2*m^2 := by
    exact hsq.trans (add_le_add_left (mul_le_mul_of_nonneg_right hscale (sq_nonneg _)) _)
  have hdiv : x^2/(2*(v : ℝ)) ≤ (x-m)^2 + m^2/(v : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*(v : ℝ))).mpr
    convert hsq' using 1
    field_simp
  have hExp : -((x-m)^2) ≤ m^2/(v : ℝ) + -(x^2)/(2*(v : ℝ)) := by
    rw [neg_div]
    linarith only [hdiv]
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hvS : 0 < Real.sqrt (2*(v : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hS : Real.sqrt (2*Real.pi*(v : ℝ)) = Real.sqrt Real.pi * Real.sqrt (2*(v : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1
    ring
  unfold gaussianPDFReal
  push_cast
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, div_one, sub_zero, hS]
  calc
    _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (m^2/(v : ℝ) + -(x^2)/(2*(v : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      field_simp

/-- The envelope's constant depends on the output dimension and quadratic
mean energy, and it is uniform over the received value. -/
theorem coherentGaussianDensity_le_envelope {ι : Type*} [Fintype ι]
    (m x : ι → ℝ) {v : ℝ≥0} (hv : 1 ≤ v) :
    coherentGaussianDensity m x ≤
      Real.sqrt (2*(v : ℝ)) ^ Fintype.card ι * Real.exp ((∑ i, (m i)^2)/(v : ℝ)) *
      gaussianEnvelope v x := by
  calc
    _ ≤ ∏ i, Real.sqrt (2*(v : ℝ)) * Real.exp ((m i)^2/(v : ℝ)) * gaussianPDFReal 0 v (x i) :=
      Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _) (fun i _ =>
        gaussianPDFReal_le_envelope (m i) (x i) hv)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        ← Real.exp_sum, ← Finset.sum_div]
      rfl

open Lean in
run_cmd do
  for decl in #[``gaussianEnvelope_integrable, ``gaussianEnvelope_integral,
      ``coherentGaussianDensity_le_envelope] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
