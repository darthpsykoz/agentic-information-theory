import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinLowerTail

/-! Exact entropy objective of the compact dual pair in surviving cosine modes. -/

open Filter MeasureTheory Real Set

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def entropyCosCoefficient (j : ℕ) : ℝ :=
  1/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1))

private theorem entropyCosCoefficient_nonneg (j : ℕ) : 0 ≤ entropyCosCoefficient j := by
  unfold entropyCosCoefficient
  have h : 0 ≤ ((j : ℝ)+2)^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  positivity

private theorem entropyCosCoefficient_summable : Summable entropyCosCoefficient := by
  by_contra hn
  have h : (∑' j, entropyCosCoefficient j) = 1/4 := by
    convert bernstein_weight_tail (d := 1) le_rfl using 1
    · congr 1
      funext j
      unfold entropyCosCoefficient
      push_cast
      ring
    · norm_num
  rw [tsum_eq_zero_of_not_summable hn] at h
  norm_num at h

private theorem entropy_cos_moment_summable (μ : Measure BernsteinInterval) [IsFiniteMeasure μ] :
    Summable (fun j : ℕ => entropyCosCoefficient j * bernsteinCosineMoment μ ((j : ℤ)+2)) := by
  apply (entropyCosCoefficient_summable.mul_right (μ.real univ)).of_norm_bounded
  intro j
  unfold bernsteinCosineMoment
  rw [norm_mul, Real.norm_of_nonneg (entropyCosCoefficient_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (entropyCosCoefficient_nonneg _)
  simpa only [one_mul] using (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x : BernsteinInterval => cos (((j : ℤ)+2 : ℤ)*arccos (1-2*(x : ℝ))))
    (Eventually.of_forall fun x : BernsteinInterval => by
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _))

private theorem entropy_interval_integral_fourier (μ : Measure BernsteinInterval) [IsFiniteMeasure μ] :
    (∫ x : BernsteinInterval, (x : ℝ)*Real.log (x : ℝ) ∂μ) =
      (1/2-Real.log 2)*bernsteinCosineMoment μ 0+(Real.log 2-3/4)*bernsteinCosineMoment μ 1+
      ∑' j : ℕ, entropyCosCoefficient j * bernsteinCosineMoment μ ((j : ℤ)+2) := by
  let θ (x : BernsteinInterval) := arccos (1-2*(x : ℝ))
  let g₀ (x : BernsteinInterval) := (1/2-Real.log 2)*cos (0*θ x)
  let g₁ (x : BernsteinInterval) := (Real.log 2-3/4)*cos (1*θ x)
  let F (j : ℕ) (x : BernsteinInterval) := entropyCosCoefficient j*cos (((j : ℝ)+2)*θ x)
  have hθ : Continuous θ := by unfold θ; fun_prop
  have hi (k : ℝ) : Integrable (fun x : BernsteinInterval => cos (k*θ x)) μ :=
    (integrable_const (1 : ℝ)).mono' ((by fun_prop : Continuous (fun x => cos (k*θ x))).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp only [Real.norm_eq_abs]; exact abs_cos_le_one (k*θ x))
  have hFc (j : ℕ) : Continuous (F j) := by unfold F; fun_prop
  have hFi (j : ℕ) : Integrable (F j) μ := (hi _).const_mul _
  have hbound (j : ℕ) (x : BernsteinInterval) : ‖F j x‖ ≤ entropyCosCoefficient j := by
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (entropyCosCoefficient_nonneg _),Real.norm_eq_abs]
    exact mul_le_of_le_one_right (entropyCosCoefficient_nonneg _) (abs_cos_le_one _)
  have hFS : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) := by
    apply (entropyCosCoefficient_summable.mul_right (μ.real univ)).of_nonneg_of_le
      (fun j => integral_nonneg (fun _ => norm_nonneg _))
    intro j
    simpa [MeasureTheory.integral_const, smul_eq_mul, mul_comm (μ.real univ)] using
      integral_mono (hFi j).norm (integrable_const (entropyCosCoefficient j)) (hbound j)
  have hTi : Integrable (fun x => ∑' j, F j x) μ := by
    apply (integrable_const (∑' j, entropyCosCoefficient j)).mono'
      (Measurable.tsum (fun j => (hFc j).measurable)).aestronglyMeasurable
    filter_upwards with x
    have hh : Summable (fun j => ‖F j x‖) :=
      entropyCosCoefficient_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j x)
    exact (norm_tsum_le_tsum_norm hh).trans
      (hh.tsum_le_tsum (fun j => hbound j x) entropyCosCoefficient_summable)
  have hpoint (x : BernsteinInterval) : bernsteinCosinePoint (θ x) = (x : ℝ) := by
    have hx := x.property
    have hlow : -1 ≤ 1-2*(x : ℝ) := by linarith [hx.2]
    have hhigh : 1-2*(x : ℝ) ≤ 1 := by linarith [hx.1]
    unfold bernsteinCosinePoint θ
    rw [Real.cos_arccos hlow hhigh]
    ring
  have he (x : BernsteinInterval) : (x : ℝ)*Real.log (x : ℝ) = g₀ x+g₁ x+∑' j, F j x := by
    rw [← hpoint x, bernsteinCosineEntropy_expansion]
    unfold g₀ g₁ F entropyCosCoefficient
    simp only [zero_mul,one_mul,cos_zero,mul_one,div_eq_mul_inv]
    congr 2
    funext j
    ring
  have hg₀ : Integrable g₀ μ := (hi 0).const_mul _
  have hg₁ : Integrable g₁ μ := (hi 1).const_mul _
  simp_rw [he]
  have hGi : Integrable (fun x => g₀ x+g₁ x) μ := hg₀.add hg₁
  rw [MeasureTheory.integral_add hGi hTi, MeasureTheory.integral_add hg₀ hg₁,
    ← integral_tsum_of_summable_integral_norm hFi hFS]
  have hl₀ : (∫ x, g₀ x ∂μ) = (1/2-Real.log 2)*bernsteinCosineMoment μ 0 := by
    unfold g₀ bernsteinCosineMoment θ
    rw [MeasureTheory.integral_const_mul]
    norm_cast
  have hl₁ : (∫ x, g₁ x ∂μ) = (Real.log 2-3/4)*bernsteinCosineMoment μ 1 := by
    unfold g₁ bernsteinCosineMoment θ
    rw [MeasureTheory.integral_const_mul]
    norm_cast
  rw [hl₀,hl₁]
  congr 2
  funext j
  unfold F bernsteinCosineMoment θ
  rw [MeasureTheory.integral_const_mul]
  push_cast
  rfl

/-- With the actual degree-`d` constraints, the dual entropy pairing is exactly the high-frequency series. -/
theorem bernstein_entropy_cosine_moment_tail (μ ν : Measure BernsteinInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d : ℕ} (hd : 1 ≤ d)
    (hzero : ∀ k : ℤ, k.natAbs ≤ d → bernsteinCosineMoment μ k = bernsteinCosineMoment ν k) :
    (∫ x : BernsteinInterval, (x : ℝ)*Real.log (x : ℝ) ∂μ) -
      (∫ x : BernsteinInterval, (x : ℝ)*Real.log (x : ℝ) ∂ν) =
      ∑' j : ℕ, (bernsteinCosineMoment μ ((d : ℤ)+j+1)-bernsteinCosineMoment ν ((d : ℤ)+j+1)) /
          (((d : ℝ)+j+1)*(((d : ℝ)+j+1)^2-1)) := by
  rw [entropy_interval_integral_fourier,entropy_interval_integral_fourier,
    hzero 0 (by simp),hzero 1 (by simpa using hd),add_sub_add_left_eq_sub,
    ← (entropy_cos_moment_summable μ).tsum_sub (entropy_cos_moment_summable ν)]
  have hS := (entropy_cos_moment_summable μ).sub (entropy_cos_moment_summable ν)
  rw [← hS.sum_add_tsum_nat_add (d-1)]
  have hlow : (∑ j ∈ Finset.range (d-1),
      (entropyCosCoefficient j * bernsteinCosineMoment μ ((j : ℤ)+2) -
        entropyCosCoefficient j * bernsteinCosineMoment ν ((j : ℤ)+2))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j+2 ≤ d := by have := Finset.mem_range.mp hj; omega
    have ha : ((j : ℤ)+2).natAbs ≤ d := by
      rw [show (j : ℤ)+2 = ((j+2 : ℕ) : ℤ) by simp, Int.natAbs_natCast]
      exact hj'
    rw [hzero _ ha, sub_self]
  rw [hlow,zero_add]
  congr 1
  funext j
  have hr : ((j+(d-1) : ℕ) : ℝ)+2 = (d : ℝ)+j+1 := by push_cast [Nat.cast_sub hd]; ring
  have hi : ((j+(d-1) : ℕ) : ℤ)+2 = (d : ℤ)+j+1 := by push_cast [Nat.cast_sub hd]; ring
  simp only [entropyCosCoefficient, hr,hi]
  ring

run_cmd do
  for declaration in #[``bernstein_entropy_cosine_moment_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
