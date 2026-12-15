import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPolynomial

/-! The upper finite-degree Bernstein comparison for the signed cosine objective. -/

open Filter MeasureTheory Real Set VectorMeasure
open scoped ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The entropy function paired with the weighted real-line signed measure. -/
noncomputable def bernsteinWeightedEntropy (ν : SignedMeasure ℝ) (d : ℕ) : ℝ :=
  ∫ᵛ r, (bernsteinCosinePoint (r/d)*Real.log (bernsteinCosinePoint (r/d))) *
    bernsteinFejerWindow (r/d) ∂<•ν

/-- A best degree-`d` polynomial controls the magnitude of the weighted entropy functional. -/
theorem bernsteinWeightedEntropy_abs_le_error (ν : SignedMeasure ℝ) (hν : ν.totalVariation univ ≤ 1)
    {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ s ∈ Icc (-((d : ℝ)+1)/(d : ℝ)) (((d : ℝ)+1)/(d : ℝ)),
      realSignedCosineTransform ν s = 0) :
    |bernsteinWeightedEntropy ν d| ≤ bernsteinBestPolynomialError d := by
  apply bernsteinBestPolynomialError_eq_inf
  intro p hp
  let x (r : ℝ) := bernsteinCosinePoint (r/d)
  let W (r : ℝ) := bernsteinFejerWindow (r/d)
  let f (r : ℝ) := x r*Real.log (x r)
  let g (r : ℝ) := p.eval (x r)
  have hx : Continuous x := by unfold x bernsteinCosinePoint; fun_prop
  have hW : Continuous W := by unfold W; fun_prop
  have hf : Continuous f := Real.continuous_mul_log.comp hx
  have hg : Continuous g := p.continuous.comp hx
  have hWbd (r : ℝ) : |W r| ≤ 1 := by
    have h := bernsteinFejerWindow_mem_Icc (r/d)
    rw [abs_of_nonneg h.1]
    exact h.2
  have hfb (r : ℝ) : |f r| ≤ bernsteinPolynomialError 0 := by
    simpa [f] using bernsteinPolynomialError_bound 0 (bernsteinCosinePoint_mem_Icc (r/d))
  have hgb (r : ℝ) : |g r| ≤ bernsteinPolynomialError p+bernsteinPolynomialError 0 := by
    have h := abs_add_le (g r-f r) (f r)
    rw [sub_add_cancel, abs_sub_comm] at h
    exact h.trans (add_le_add (bernsteinPolynomialError_bound p (bernsteinCosinePoint_mem_Icc (r/d))) (hfb r))
  have hfi : ν.Integrable (fun r => f r*W r) := by
    apply bernstein_window_integrable ν (C := bernsteinPolynomialError 0) (hf.mul hW)
    intro r
    change ‖f r*W r‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hWbd r)).trans (hfb r)
  have hgi : ν.Integrable (fun r => g r*W r) := by
    apply bernstein_window_integrable ν (C := bernsteinPolynomialError p+bernsteinPolynomialError 0)
      (hg.mul hW)
    intro r
    change ‖g r*W r‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hWbd r)).trans (hgb r)
  have hzero : (∫ᵛ r, g r*W r ∂<•ν) = 0 := bernstein_polynomial_window_zero ν hd hgap p hp
  have he : bernsteinWeightedEntropy ν d = ∫ᵛ r, (f r-g r)*W r ∂<•ν := by
    unfold bernsteinWeightedEntropy
    simp_rw [sub_mul]
    rw [VectorMeasure.integral_fun_sub hfi hgi, hzero, sub_zero]
  rw [he]
  apply bernstein_signed_integral_abs_le ν ((hf.sub hg).mul hW).measurable
    (bernsteinPolynomialError_nonneg p) _ hν
  intro r
  change |(f r-g r)*W r| ≤ _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hWbd r)).trans
    (bernsteinPolynomialError_bound p (bernsteinCosinePoint_mem_Icc (r/d)))

private noncomputable def bernsteinWeight (k : ℝ) : ℝ := 1/(k*(k^2-1))

private theorem bernsteinWeight_nonneg {k : ℝ} (hk : 1 < k) : 0 ≤ bernsteinWeight k := by
  have hk₀ : 0 < k := by linarith
  have hk' : 0 ≤ k^2-1 := by nlinarith
  unfold bernsteinWeight
  positivity

private theorem bernsteinWeight_summable : Summable (fun j : ℕ => bernsteinWeight ((j : ℝ)+2)) := by
  by_contra h
  have ht := bernstein_weight_tail (d := 1) le_rfl
  have ht' : (∑' j : ℕ, bernsteinWeight ((j : ℝ)+2)) = 1/4 := by
    convert ht using 1
    · congr 1
      funext j
      norm_num [bernsteinWeight]
      ring
    · norm_num
  rw [tsum_eq_zero_of_not_summable h] at ht'
  norm_num at ht'

set_option maxHeartbeats 1200000 in
/-- The weighted signed integral of the actual entropy function is its tail of surviving cosine modes. -/
theorem bernsteinWeightedEntropy_eq_tail (ν : SignedMeasure ℝ) {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ s ∈ Icc (-((d : ℝ)+1)/(d : ℝ)) (((d : ℝ)+1)/(d : ℝ)),
      realSignedCosineTransform ν s = 0) :
    bernsteinWeightedEntropy ν d =
      ∑' j : ℕ, (∫ᵛ r, cos (((d : ℝ)+j+1)*(r/d))*bernsteinFejerWindow (r/d) ∂<•ν) /
          (((d : ℝ)+j+1)*(((d : ℝ)+j+1)^2-1)) := by
  let W (r : ℝ) := bernsteinFejerWindow (r/d)
  let M (k : ℝ) (r : ℝ) := cos (k*(r/d))*W r
  let a (j : ℕ) := bernsteinWeight ((j : ℝ)+2)
  let F (j : ℕ) (r : ℝ) := a j*M ((j : ℝ)+2) r
  let P (r : ℝ) := (1/2-Real.log 2)*M 0 r + (Real.log 2-3/4)*M 1 r
  let T (r : ℝ) := ∑' j : ℕ, F j r
  have hνfin : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  have ha0 (j : ℕ) : 0 ≤ a j := bernsteinWeight_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hMc (k : ℝ) : Continuous (M k) := by
    unfold M W
    fun_prop
  have hMb (k r : ℝ) : ‖M k r‖ ≤ 1 := by
    have hW := bernsteinFejerWindow_mem_Icc (r/d)
    unfold M W
    rw [norm_mul, Real.norm_eq_abs (cos _), Real.norm_of_nonneg hW.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hW.2).trans (abs_cos_le_one _)
  have hb (j : ℕ) (r : ℝ) : ‖F j r‖ ≤ a j := by
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (ha0 j)]
    exact mul_le_of_le_one_right (ha0 j) (hMb _ r)
  have hFmeas (j : ℕ) : Measurable (F j) := ((hMc _).const_mul _).measurable
  have ha : Summable a := bernsteinWeight_summable
  have hFsum (r : ℝ) : Summable (fun j => F j r) := ha.of_norm_bounded (fun j => hb j r)
  have hsum : HasSum (fun j => ∫ᵛ r, F j r ∂<•ν) (∫ᵛ r, T r ∂<•ν) := by
    apply VectorMeasure.hasSum_integral_of_dominated_convergence
      (fun j _ => a j) (fun j => (hFmeas j).aestronglyMeasurable)
      (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall (fun _ => ha))
      (integrable_const (∑' j, a j))
      (Eventually.of_forall (fun r => (hFsum r).hasSum))
  have hTi : ν.Integrable T := by
    apply (integrable_const (∑' j, a j)).mono' (Measurable.tsum hFmeas).aestronglyMeasurable
    filter_upwards with r
    exact (norm_tsum_le_tsum_norm ((ha.of_norm_bounded (fun j => by simpa using hb j r)))).trans
      (Summable.tsum_le_tsum (fun j => hb j r) (ha.of_norm_bounded (fun j => by simpa using hb j r)) ha)
  have hMi (k : ℝ) : ν.Integrable (M k) := bernstein_window_integrable ν (hMc k) (hMb k)
  have hPi : ν.Integrable P := ((hMi 0).const_mul _).add ((hMi 1).const_mul _)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hzero (k : ℝ) (hk : |k| ≤ (d : ℝ)) : (∫ᵛ r, M k r ∂<•ν) = 0 :=
    bernsteinFejer_window_low_mode ν hd0 hgap hk
  have hPzero : (∫ᵛ r, P r ∂<•ν) = 0 := by
    let c₀ := 1/2-Real.log 2
    let c₁ := Real.log 2-3/4
    have h₀ : ν.Integrable (fun r => c₀ * M 0 r) := (hMi 0).const_mul c₀
    have h₁ : ν.Integrable (fun r => c₁ * M 1 r) := (hMi 1).const_mul c₁
    change (∫ᵛ r, c₀ * M 0 r + c₁ * M 1 r ∂<•ν) = _
    rw [VectorMeasure.integral_fun_add h₀ h₁]
    have hw₀ : (∫ᵛ r, c₀ * M 0 r ∂<•ν) = 0 := by
      change (∫ᵛ r, c₀ • M 0 r ∂<•ν) = _
      rw [VectorMeasure.integral_fun_smul, hzero 0 (by simpa using hd0.le), smul_zero]
    have hw₁ : (∫ᵛ r, c₁ * M 1 r ∂<•ν) = 0 := by
      change (∫ᵛ r, c₁ • M 1 r ∂<•ν) = _
      rw [VectorMeasure.integral_fun_smul, hzero 1 (by simpa using hd1), smul_zero]
    rw [hw₀, hw₁, add_zero]
  have he (r : ℝ) : (bernsteinCosinePoint (r/d)*Real.log (bernsteinCosinePoint (r/d)))*W r =
      P r+T r := by
    rw [bernsteinCosineEntropy_expansion, add_mul, add_mul]
    unfold P T F a bernsteinWeight M
    rw [← tsum_mul_right, zero_mul, cos_zero, one_mul, one_mul]
    simp only [div_eq_mul_inv]
    congr 1
    · ring
    · congr 1
      funext j
      ring
  unfold bernsteinWeightedEntropy
  simp_rw [show (fun r => (bernsteinCosinePoint (r/d)*Real.log (bernsteinCosinePoint (r/d))) *
      bernsteinFejerWindow (r/d)) = fun r => P r+T r from funext he]
  rw [VectorMeasure.integral_fun_add hPi hTi, hPzero, zero_add, ← hsum.tsum_eq]
  rw [← hsum.summable.sum_add_tsum_nat_add (d-1)]
  have hlow : (∑ j ∈ Finset.range (d-1), ∫ᵛ r, F j r ∂<•ν) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjd : j+2 ≤ d := by have := Finset.mem_range.mp hj; omega
    change (∫ᵛ r, a j • M ((j : ℝ)+2) r ∂<•ν) = 0
    rw [VectorMeasure.integral_fun_smul, hzero _ (by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hjd), smul_zero]
  rw [hlow, zero_add]
  congr 1
  funext j
  have he' : ((j+(d-1) : ℕ) : ℝ)+2 = (d : ℝ)+j+1 := by
    push_cast [Nat.cast_sub hd]
    ring
  change (∫ᵛ r, (a (j+(d-1))) • M _ r ∂<•ν) = _
  rw [VectorMeasure.integral_fun_smul]
  simp only [a, he', M, W, bernsteinWeight, smul_eq_mul, div_eq_mul_inv, one_mul]
  ring

/-- The exact upper Bernstein bound at the level of each admissible signed cosine objective. -/
theorem bernsteinCosineTail_le (ν : SignedMeasure ℝ) (hν : ν.totalVariation univ ≤ 1)
    {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ s ∈ Icc (-((d : ℝ)+1)/(d : ℝ)) (((d : ℝ)+1)/(d : ℝ)),
      realSignedCosineTransform ν s = 0) :
    realCosineTail ν (((d : ℝ)+1)/(d : ℝ)) ≤
      (d : ℝ)^2*bernsteinBestPolynomialError d+(d : ℝ)/(2*((d : ℝ)+1)^2*((d : ℝ)+2)) := by
  let D : ℝ := ((d : ℝ)+1)/(d : ℝ)
  let μ : Measure ℝ := volume.restrict (Ioi D)
  let h := realSignedCosineTransform ν
  let Φ := bernsteinUpperDensity d
  let a (s : ℝ) : ℝ := 1/s^3
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D := by unfold D; positivity
  have hhm : Measurable h := bernstein_cosineProfile_measurable ν
  have haeq : a =ᵐ[μ] fun s => s ^ (-(3 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi D) measurableSet_Ioi] with s hs
    change 1/s^3 = s ^ (-(3 : ℝ))
    rw [Real.rpow_neg (hD.le.trans (le_of_lt hs)), Real.rpow_ofNat,one_div]
  have hai : Integrable a μ := (((integrableOn_Ioi_rpow_iff hD).2 (by norm_num : (-3 : ℝ) < -1))).congr haeq.symm
  have hΦi : Integrable Φ μ := (bernsteinUpperDensity_gap_mass hd).1
  have hmul {g : ℝ → ℝ} (hg : Integrable g μ) : Integrable (fun s => g s*h s) μ := by
    apply hg.mono (hg.aestronglyMeasurable.mul hhm.aestronglyMeasurable)
    filter_upwards with s
    change ‖g s*h s‖ ≤ ‖g s‖
    rw [norm_mul, Real.norm_eq_abs (h s)]
    exact mul_le_of_le_one_right (norm_nonneg _) (bernstein_cosineProfile_bound ν hν s)
  have hdiff : (∫ s, (a s-Φ s)*h s ∂μ) ≤ ∫ s, Φ s-a s ∂μ := by
    apply MeasureTheory.integral_mono_ae (hmul (hai.sub hΦi)) (hΦi.sub hai)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi D) measurableSet_Ioi] with s hs
    have hge : 0 ≤ Φ s-a s := sub_nonneg.mpr (bernsteinUpperDensity_dominates hd hs.le)
    have hlo : -1 ≤ h s := (abs_le.mp (bernstein_cosineProfile_bound ν hν s)).1
    change (a s-Φ s)*h s ≤ Φ s-a s
    rw [show (a s-Φ s)*h s = (Φ s-a s)*(-h s) by ring]
    exact mul_le_of_le_one_right hge (by linarith)
  have hweight : (∫ s, Φ s*h s ∂μ) = (d : ℝ)^2*bernsteinWeightedEntropy ν d := by
    rw [bernsteinWeightedEntropy_eq_tail ν hd hgap]
    exact bernsteinFejer_density_pairing ν hν hd hgap
  have he : realCosineTail ν D = ∫ s, a s*h s ∂μ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [haeq] with s hs
    rw [hs,mul_comm]
  have hFi : Integrable (fun s => (a s-Φ s)*h s) μ := hmul (hai.sub hΦi)
  rw [he, show (fun s => a s*h s) = fun s => Φ s*h s+(a s-Φ s)*h s by funext s; ring,
    MeasureTheory.integral_add (hmul hΦi) hFi, hweight]
  have hmass : (∫ s, Φ s-a s ∂μ) = (d : ℝ)/(2*((d : ℝ)+1)^2*((d : ℝ)+2)) :=
    bernsteinUpperDensity_excess hd
  have hbound := (le_abs_self (bernsteinWeightedEntropy ν d)).trans
    (bernsteinWeightedEntropy_abs_le_error ν hν hd hgap)
  exact add_le_add (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)) (hdiff.trans_eq hmass)

run_cmd do
  for declaration in #[``bernsteinWeightedEntropy, ``bernsteinWeightedEntropy_abs_le_error,
      ``bernsteinWeightedEntropy_eq_tail, ``bernsteinCosineTail_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
