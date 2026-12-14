import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! Recovering weighted total variation by continuous test functions on the half-line. -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem abs_clip_le {x w : ℝ} (hw : 0 ≤ w) :
    |max (-w) (min w x)| ≤ w :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_clip_le {x w f : ℝ} (hf : |f| ≤ w) :
    |f - max (-w) (min w x)| ≤ |f - x| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hf
  rcases le_or_gt x (-w) with hx | hx
  · have hxw : x ≤ w := by linarith
    rw [min_eq_right hxw, max_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (by linarith : 0 ≤ f - x)]
    linarith
  · rcases le_or_gt x w with hxw | hxw
    · rw [min_eq_right hxw, max_eq_right hx.le]
    · rw [min_eq_left hxw.le, max_eq_right (hlo.trans hhi), abs_of_nonpos (sub_nonpos.mpr hhi),
        abs_of_nonpos (by linarith : f - x ≤ 0)]
      linarith

/-- If every continuous test bounded by an envelope has signed integral at most a
fixed bound, then the integral of that envelope against the variation has the same bound. -/
theorem envelopeIntegral_le_of_signedTests (μ ν : Measure ℝ≥0)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : μ ⟂ₘ ν)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) {M b : ℝ} (hw₀ : ∀ y, 0 ≤ w y)
    (hwM : ∀ y, w y ≤ M)
    (hbound : ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, (∀ y, |g y| ≤ w y) →
      (∫ y, g y ∂μ) - (∫ y, g y ∂ν) ≤ b) :
    (∫ y, w y ∂(μ + ν)) ≤ b := by
  classical
  obtain ⟨s, hs, hμs, hνs⟩ := hm
  let f : ℝ≥0 → ℝ := s.piecewise (fun y => -w y) w
  have hfm : Measurable f := hw.measurable.neg.piecewise hs hw.measurable
  have hf_abs (y : ℝ≥0) : |f y| = w y := by
    by_cases hy : y ∈ s <;> simp [f, hy, abs_of_nonneg (hw₀ y)]
  have hfi : Integrable f (μ + ν) :=
    (integrable_const M).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, hf_abs]; exact hwM y)
  have hwi : Integrable w (μ + ν) :=
    (integrable_const M).mono' hw.measurable.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hw₀ y)]; exact hwM y)
  have hfμ : f =ᵐ[μ] w := by
    have hev : ∀ᵐ y ∂μ, y ∈ sᶜ := by
      apply mem_ae_iff.mpr
      change μ (sᶜ)ᶜ = 0
      simpa using hμs
    filter_upwards [hev] with y hy
    exact Set.piecewise_eq_of_notMem _ _ _ hy
  have hfν : f =ᵐ[ν] fun y => -w y := by
    have hev : ∀ᵐ y ∂ν, y ∈ s := mem_ae_iff.mpr hνs
    filter_upwards [hev] with y hy
    exact Set.piecewise_eq_of_mem _ _ _ hy
  have hvalue :
      (∫ y, w y ∂(μ + ν)) = (∫ y, f y ∂μ) - (∫ y, f y ∂ν) := by
    rw [integral_add_measure (integrable_add_measure.mp hwi).1
      (integrable_add_measure.mp hwi).2, integral_congr_ae hfμ, integral_congr_ae hfν,
      integral_neg, sub_neg_eq_add]
  rw [le_iff_forall_pos_lt_add]
  intro ε hε
  obtain ⟨k, hk, herror, hkc, hki⟩ :=
    hfi.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let clip : ℝ≥0 → ℝ := fun y => max (-w y) (min (w y) (k y))
  have hclipc : Continuous clip := hw.neg.max (hw.min hkc)
  have hclip (y : ℝ≥0) : |clip y| ≤ w y := abs_clip_le (hw₀ y)
  have hclip0 : HasCompactSupport clip := hk.mono (by
    intro y hy
    by_contra hn
    have hz : k y = 0 := by simpa using hn
    exact hy (by simp [clip, hz, hw₀ y, neg_nonpos.mpr (hw₀ y)]))
  let g : ZeroAtInftyContinuousMap ℝ≥0 ℝ :=
    ⟨⟨clip, hclipc⟩, by
      apply tendsto_const_nhds.congr'
      filter_upwards [hclip0.compl_mem_cocompact] with y hy
      exact image_eq_zero_of_notMem_tsupport hy |>.symm⟩
  have hgi : Integrable (fun y => g y) (μ + ν) :=
    BoundedContinuousFunction.integrable _ g.toBCF
  have herr : (∫ y, ‖f y - g y‖ ∂(μ + ν)) ≤ ε/2 := by
    apply (integral_mono (hfi.sub hgi).norm (hfi.sub hki).norm ?_).trans herror
    intro y
    change ‖f y - clip y‖ ≤ ‖f y - k y‖
    simpa only [Real.norm_eq_abs] using
      (abs_sub_clip_le (x := k y) (w := w y) ((hf_abs y).le))
  have hfParts := integrable_add_measure.mp hfi
  have hgParts := integrable_add_measure.mp hgi
  have hμerr :
      (∫ y, f y ∂μ) - (∫ y, g y ∂μ) ≤ ∫ y, ‖f y - g y‖ ∂μ := by
    rw [← integral_sub hfParts.1 hgParts.1]
    exact (le_abs_self _).trans (norm_integral_le_integral_norm _)
  have hνerr :
      (∫ y, g y ∂ν) - (∫ y, f y ∂ν) ≤ ∫ y, ‖f y - g y‖ ∂ν := by
    rw [← integral_sub hgParts.2 hfParts.2]
    simpa only [norm_sub_rev] using
      (le_abs_self _).trans (norm_integral_le_integral_norm (μ := ν) (fun y => g y - f y))
  change (∫ y, ‖(f - (fun y => g y)) y‖ ∂(μ + ν)) ≤ ε/2 at herr
  rw [integral_add_measure (hfParts.1.sub hgParts.1).norm (hfParts.2.sub hgParts.2).norm] at herr
  have hb := hbound g hclip
  rw [hvalue]
  simp only [Pi.sub_apply] at herr
  linarith

/-- Uniform bounds on the integrals of the truncated coordinate give an integrable
first moment with the same bound. -/
theorem firstMoment_le_of_truncations (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, (∫ y : ℝ≥0, min (y : ℝ) (n : ℝ) ∂ν) ≤ a) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) ν ∧ (∫ y : ℝ≥0, (y : ℝ) ∂ν) ≤ a := by
  let f (n : ℕ) (y : ℝ≥0) : ℝ := min (y : ℝ) (n : ℝ)
  have hf (n : ℕ) : Continuous (f n) := NNReal.continuous_coe.min continuous_const
  have hf₀ (n : ℕ) (y : ℝ≥0) : 0 ≤ f n y := le_min y.property (Nat.cast_nonneg n)
  have hfi (n : ℕ) : Integrable (f n) ν :=
    (integrable_const (n : ℝ)).mono' (hf n).measurable.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hf₀ n y)]
        exact min_le_right _ _)
  have hsup (y : ℝ≥0) : (⨆ n : ℕ, ENNReal.ofReal (f n y)) = ENNReal.ofReal (y : ℝ) := by
    apply le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (y : ℝ)
    have hn' := le_iSup (fun n => ENNReal.ofReal (f n y)) n
    simpa only [f, min_eq_left hn] using hn'
  have hlin : (∫⁻ y : ℝ≥0, ENNReal.ofReal (y : ℝ) ∂ν) ≤ ENNReal.ofReal a := by
    simp_rw [← hsup]
    rw [lintegral_iSup (fun n => (hf n).measurable.ennreal_ofReal)
      (fun m n hmn y => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hf₀ n))]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hInt : Integrable (fun y : ℝ≥0 => (y : ℝ)) ν := by
    refine ⟨NNReal.continuous_coe.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (y : ℝ≥0) : ‖(y : ℝ)‖ = (y : ℝ) := Real.norm_of_nonneg y.property
    simpa only [hn] using hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff ha).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun y => y.property)]
  exact hlin

open Lean in
run_cmd do
  for result in #[``envelopeIntegral_le_of_signedTests, ``firstMoment_le_of_truncations] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
