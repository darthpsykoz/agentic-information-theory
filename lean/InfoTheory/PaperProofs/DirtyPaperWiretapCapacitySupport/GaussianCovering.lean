import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CoveringExponent
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian information density and the soft-covering exponent. -/

open MeasureTheory ProbabilityTheory Real Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Centered scalar Gaussian with standard deviation a. -/
noncomputable def normalSD (a : ℝ) := gaussianReal 0 (a^2).toNNReal

instance (a : ℝ) : IsProbabilityMeasure (normalSD a) := by unfold normalSD; infer_instance

/-- Output first, then input. Here a,b are the marginal standard deviations,
ρ the correlation, and c = sqrt(1-ρ²). -/
noncomputable def gaussianIota (a b ρ c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -log c + (p.1/b)^2/2 - ((p.1/b - ρ*(p.2/a))/c)^2/2

variable {a b ρ c : ℝ}

private theorem normal_pdf (ha : 0 < a) (x m : ℝ) :
    gaussianPDFReal m (a^2).toNNReal x =
      (Real.sqrt (2*π) * a)⁻¹ * exp (-((x-m)/a)^2/2) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _),
    sqrt_mul (by positivity : 0 ≤ 2*π), sqrt_sq ha.le]
  congr 2
  field_simp

/-- Multiplying by the marginal density recovers the Gaussian conditional
density, with mean ρ b x/a and variance b²(1-ρ²). -/
theorem gaussianIota_pdf (hb : 0 < b) (hc : 0 < c) (a ρ x y : ℝ) :
    gaussianPDFReal 0 (b^2).toNNReal y * exp (gaussianIota a b ρ c (y,x)) =
    gaussianPDFReal (b*(ρ*(x/a))) ((b*c)^2).toNNReal y := by
  rw [normal_pdf hb, normal_pdf (mul_pos hb hc), mul_assoc, ← exp_add]
  have h : -((y-0)/b)^2/2 + gaussianIota a b ρ c (y,x) =
      -log c + -((y-b*(ρ*(x/a)))/(b*c))^2/2 := by
    unfold gaussianIota
    rw [sub_zero, ← div_div, sub_div (a := y) (b := b*(ρ*(x/a))) (c := b),
      mul_div_cancel_left₀ _ hb.ne']
    ring
  rw [h, exp_add, exp_neg, exp_log hc, ← mul_assoc, ← mul_inv, mul_assoc]

private theorem swap_iota (hc : 0 < c) (hr : c^2 = 1-ρ^2) (a b x y : ℝ) :
    gaussianIota a b ρ c (y,x) = gaussianIota b a ρ c (x,y) := by
  unfold gaussianIota
  generalize y / b = v
  generalize x / a = u
  field_simp
  rw [hr]
  ring

private theorem normalizes (ha : 0 < a) (hc : 0 < c) (hr : c^2 = 1-ρ^2) (b y : ℝ) :
    (∫ x, exp (gaussianIota a b ρ c (y,x)) ∂normalSD a) = 1 := by
  unfold normalSD
  rw [integral_gaussianReal_eq_integral_smul (by positivity : (a^2).toNNReal ≠ 0)]
  simp_rw [smul_eq_mul, swap_iota hc hr a b, gaussianIota_pdf ha hc]
  exact integral_gaussianPDFReal_eq_one _ (by positivity)

private theorem exp_square_integrable (hb : 0 < b) :
    Integrable (fun y => exp ((y/b)^2/4)) (normalSD b) := by
  by_contra h
  have hh := integral_undef h
  unfold normalSD at hh
  rw [integral_gaussianReal_eq_integral_smul (by positivity : (b^2).toNNReal ≠ 0)] at hh
  have he (y : ℝ) : gaussianPDFReal 0 (b^2).toNNReal y • exp ((y/b)^2/4) =
      (Real.sqrt (2*π) * b)⁻¹ * exp (-(1/(4*b^2)) * y^2) := by
    rw [smul_eq_mul, normal_pdf hb, mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [he, integral_const_mul, integral_gaussian] at hh
  exact (show 0 < (Real.sqrt (2*π) * b)⁻¹ *
    Real.sqrt (π/(1/(4*b^2))) by positivity).ne' hh


private theorem gaussian_tilt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : c^2 = 1-ρ^2) :
    1 ∈ interior (integrableExpSet (gaussianIota a b ρ c) ((normalSD b).prod (normalSD a))) := by
  let f := gaussianIota a b ρ c
  have hf : Measurable f := by unfold f gaussianIota; fun_prop
  let g := fun y : ℝ => exp (-log c/2) * exp ((y/b)^2/4)
  have hg : Integrable g (normalSD b) := (exp_square_integrable hb).const_mul _
  have h0 (y : ℝ) : 0 ≤ g y := by unfold g; positivity
  have h1 (y : ℝ) : Integrable (fun x => exp (f (y,x))) (normalSD a) := by
    by_contra h
    have hne : (∫ x, exp (f (y,x)) ∂normalSD a) = 1 := normalizes ha hc hr b y
    simpa [integral_undef h] using hne
  have hi : Integrable (fun p => g p.1 * exp (f p)) ((normalSD b).prod (normalSD a)) := by
    apply (integrable_prod_iff (by unfold g; fun_prop)).mpr
    refine ⟨Filter.Eventually.of_forall fun y => (h1 y).const_mul (g y), ?_⟩
    have hnorm (y x : ℝ) : ‖g y * exp (f (y,x))‖ = g y * exp (f (y,x)) :=
      Real.norm_of_nonneg (mul_nonneg (h0 _) (exp_pos _).le)
    simp_rw [hnorm, integral_const_mul, f, normalizes ha hc hr b, mul_one]
    exact hg
  have h3 : Integrable (fun p => exp ((3/2)*f p)) ((normalSD b).prod (normalSD a)) := by
    refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    unfold g
    rw [← exp_add, ← exp_add, exp_le_exp]
    unfold f gaussianIota
    nlinarith [sq_nonneg ((p.1/b - ρ*(p.2/a))/c)]
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Ioo_mem_nhds (show (0:ℝ) < 1 by norm_num)
    (show (1:ℝ) < 3/2 by norm_num)) ?_
  exact fun t ht => integrable_exp_mul_of_nonneg_of_le h3 ht.1.le ht.2.le

/-- Conditional output density divided by the marginal output density. -/
noncomputable def gaussianRatio (a b ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal (b*(ρ*(p.2/a))) ((b*Real.sqrt (1-ρ^2))^2).toNNReal p.1 /
    gaussianPDFReal 0 (b^2).toNNReal p.1

/-- Lemma 6, in marginal-density coordinates. Mutual information is the
integral of L log L under the product of the two marginals, and TV is
half the absolute density difference integrated under the output law.
The bound holds for every n, with exactly the printed floor. -/
theorem gaussian_soft_covering (ha : 0 < a) (hb : 0 < b) (hr : |ρ| < 1)
    {J : ℝ} (hJ : (∫ p, gaussianRatio a b ρ p * log (gaussianRatio a b ρ p)
      ∂(normalSD b).prod (normalSD a)) < J) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ,
      expectedTV (books (normalSD a) n) (books (normalSD b) n) ⌊exp (n*J)⌋₊
        (fun p => ∏ i, gaussianRatio a b ρ (p.1 i, p.2 i)) ≤ 2 * exp (-(n:ℝ)*β) := by
  let c := Real.sqrt (1-ρ^2)
  have hr' : 0 < 1-ρ^2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hc : 0 < c := Real.sqrt_pos.mpr hr'
  have he : c^2 = 1-ρ^2 := Real.sq_sqrt hr'.le
  have hratio (p : ℝ × ℝ) : gaussianRatio a b ρ p = exp (gaussianIota a b ρ c p) := by
    unfold gaussianRatio
    rw [div_eq_iff (gaussianPDFReal_pos _ _ _ (by positivity)).ne', mul_comm (exp _) _]
    exact (gaussianIota_pdf hb hc a ρ p.2 p.1).symm
  simp_rw [hratio, log_exp, mul_comm (exp _) (gaussianIota _ _ _ _ _)] at hJ
  have hf : Measurable (gaussianIota a b ρ c) := by unfold gaussianIota; fun_prop
  have h := iid_soft_covering hf (normalizes ha hc he b) (gaussian_tilt ha hb hc he) hJ
  simp_rw [blockLog, Real.exp_sum] at h
  simp_rw [hratio]
  exact h


run_cmd do
  for result in #[``gaussianIota_pdf, ``gaussian_soft_covering] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
