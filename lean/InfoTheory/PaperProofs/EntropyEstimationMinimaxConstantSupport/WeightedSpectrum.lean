import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumDensity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumEndpoints
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseEnvelope
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseDecay

/-! Appendix B. Approximation of the inverse transforms in weighted L¹. -/

open Filter Set MeasureTheory Polynomial Real
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem weighted_band_error {l u : ℝ} (hlu : l ≤ u)
    (p f : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    (he : ∀ j : ℕ, j < 6 → iteratedDeriv j p l = 0 ∧ iteratedDeriv j p u = 0)
    (hl : f =ᶠ[𝓝 l] fun _ => 0) (hu : f =ᶠ[𝓝 u] fun _ => 0)
    {ε : ℝ} (hε : 0 < ε) (happrox : ∀ j : ℕ, j ≤ 6 → ∀ x ∈ Icc l u,
      |iteratedDeriv j p x - iteratedDeriv j f x| < ε) :
    let err := fun r => (1+r^2) * |bandInverse l u p r - bandInverse l u f r|
    Integrable err ∧ (∫ r, err r) ≤ (u-l)*ε/π *
      ∫ r : ℝ, (1+r^2) * (if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6) := by
  intro err
  let E := fun r : ℝ => (1+r^2) * (if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)
  let C := (u-l)*ε/π
  have hsub (j : ℕ) (x : ℝ) : iteratedDeriv j (p-f) x =
      iteratedDeriv j p x - iteratedDeriv j f x :=
    iteratedDeriv_sub (hp.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))
  have hj (j : ℕ) (hj : j < 6) :
      iteratedDeriv j (p-f) l = 0 ∧ iteratedDeriv j (p-f) u = 0 := by
    rw [hsub,hsub,hl.iteratedDeriv_eq j,hu.iteratedDeriv_eq j]
    simpa using he j hj
  have hb (j : ℕ) (hj : j ≤ 6) (x : ℝ) (hx : x ∈ Icc l u) :
      |iteratedDeriv j (p-f) x| ≤ ε := by
    rw [hsub]
    exact (happrox j hj x hx).le
  have hmajor (r : ℝ) : err r ≤ C * E r := by
    have h := bandInverse_decay hlu (p-f) (hp.sub hf) hj hε hb r
    have hid : bandInverse l u (p-f) r = bandInverse l u p r - bandInverse l u f r := by
      unfold bandInverse
      simp only [Pi.sub_apply,sub_mul]
      rw [intervalIntegral.integral_sub,sub_div]
      · exact (hp.continuous.mul (by fun_prop)).intervalIntegrable _ _
      · exact (hf.continuous.mul (by fun_prop)).intervalIntegrable _ _
    rw [hid] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+r^2)).trans_eq (by unfold C E; ring)
  have hE : Integrable (fun r => C * E r) := inverseEnvelope_integrable.const_mul C
  have hcont : Continuous err := by
    exact (by fun_prop : Continuous (fun r : ℝ => 1+r^2)).mul
      (((bandInverse_continuous l u p hp.continuous).sub
        (bandInverse_continuous l u f hf.continuous)).abs)
  have hi : Integrable err := by
    apply hE.mono' hcont.aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold err; positivity : 0 ≤ err r)]
    exact hmajor r
  refine ⟨hi,(integral_mono hi hE hmajor).trans_eq ?_⟩
  exact integral_const_mul C E

/-- Fixed endpoints and simultaneous spectral and weighted spatial accuracy. -/
theorem exists_computableSpectrum_weighted {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {L U : ℝ} (hL : 1 < L) (hU : L < U)
    (hgap : ∀ x, |x| ≤ L → f x = 0) (hsup : ∀ x, U < |x| → f x = 0) :
    ∃ l u : ℚ, 1 < (l:ℝ) ∧ (l:ℝ) < L ∧ U < (u:ℝ) ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℚ[X],
        let p := fun x => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval x
        let err := fun r => (1+r^2) * |computableSpectrumInverse l u q r - bandInverse l u f r|
        (∀ x ∈ Icc (l:ℝ) u, |p x - f x| < η) ∧ Integrable err ∧ (∫ r, err r) < η := by
  obtain ⟨l,u,hl,hl',hu,h⟩ := exists_computableSpectrum_Csix hf hL hU hgap hsup
  refine ⟨l,u,hl,hl',hu,?_⟩
  intro η hη
  let M := ((u:ℝ)-l)/π * ∫ r : ℝ, (1+r^2) * (if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)
  let ε := η/(1+|M|)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ η := div_le_self hη.le (by simp)
  obtain ⟨q,hq⟩ := h ε hε
  refine ⟨q,?_⟩
  intro p err

  have hp : ContDiff ℝ ∞ p := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ)
      ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)) x (mem_univ _)).contDiffAt
  have hfl : f =ᶠ[𝓝 (l:ℝ)] fun _ => 0 := by
    have hleft : |(l:ℝ)| < L := by rwa [abs_of_pos (by linarith : 0 < (l:ℝ))]
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hleft)] with y hy
    exact hgap y (le_of_lt hy)
  have hfu : f =ᶠ[𝓝 (u:ℝ)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hu] with y hy
    exact hsup y (lt_of_lt_of_le hy (le_abs_self y))
  obtain ⟨hi,hi'⟩ := weighted_band_error (by linarith : (l:ℝ) ≤ u)
    p f hp hf (spectrum_endpoints l u q) hfl hfu hε hq
  refine ⟨fun x hx => ?_,hi,hi'.trans_lt ?_⟩
  · simpa only [iteratedDeriv_zero] using (hq 0 (by decide) x hx).trans_le hε'
  · have he : ε * (1+|M|) = η := div_mul_cancel₀ _ (by positivity)
    apply lt_of_eq_of_lt (b := ε * M) (by unfold M; ring)
    exact (mul_lt_mul_of_pos_left (by linarith [le_abs_self M] : M < 1 + |M|) hε).trans_eq he


run_cmd do
  for result in #[``exists_computableSpectrum_weighted] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
