import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic

/-! The boundary weak-type estimate for the Herglotz function in the scalar proof. -/

open Complex Metric MeasureTheory Filter Set Real
open scoped BigOperators Topology Interval

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The Herglotz function formed from the reflected roots. -/
def rootHerglotz {L : ℕ} (a : Fin L → ℂ) (z : ℂ) : ℂ :=
  ∑ i, (1 + a i*z) / (1 - a i*z)

/-- The complex function whose real part bounds the boundary event. -/
def tailTransform (v : ℝ) (w : ℂ) : ℂ := w / ((v : ℂ) + w)

private theorem tailTransform_denom_ne {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : 0 ≤ w.re) :
    (v : ℂ) + w ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

/-- Real-part identity used in the scalar proof, with its exact denominator. -/
theorem tailTransform_re {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : 0 ≤ w.re) :
    (tailTransform v w).re = (v*w.re + ‖w‖^2) / ‖(v : ℂ) + w‖^2 := by
  rw [tailTransform, Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply w]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  ring

private theorem tailTransform_re_bounds {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : 0 ≤ w.re) :
    (tailTransform v w).re ∈ Icc (0 : ℝ) 1 := by
  have hp := pow_pos (norm_pos_iff.mpr (tailTransform_denom_ne hv hw)) 2
  rw [tailTransform_re hv hw]
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg hv.le hw) (sq_nonneg _)) hp.le
  · apply (div_le_iff₀ hp).2
    simp only [one_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    nlinarith only [mul_nonneg hv.le hw, sq_nonneg v]

theorem half_le_tailTransform_re {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : 0 ≤ w.re) (h : v ≤ ‖w‖) :
    (1/2 : ℝ) ≤ (tailTransform v w).re := by
  have hp := pow_pos (norm_pos_iff.mpr (tailTransform_denom_ne hv hw)) 2
  rw [tailTransform_re hv hw]
  apply (le_div_iff₀ hp).2
  have hs : v^2 ≤ ‖w‖^2 := by gcongr
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add] at hs ⊢
  linarith only [hs, show ((1 : ℝ)/2)*((v+w.re)*(v+w.re)+w.im*w.im) -
      (v*w.re + (w.re*w.re+w.im*w.im)) = (v^2-(w.re*w.re+w.im*w.im))/2 by ring]

private theorem cayley_re_nonneg {b : ℂ} (hb : ‖b‖ ≤ 1) (hn : 1-b ≠ 0) :
    0 ≤ ((1+b)/(1-b)).re := by
  have he : ((1+b)/(1-b)).re = (1-‖b‖^2)/‖1-b‖^2 := by
    rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply b]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_add, zero_sub]
    ring
  rw [he]
  apply div_nonneg _ (sq_nonneg _)
  have hnrm := norm_nonneg b
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ 1+‖b‖)]

private theorem rootHerglotz_re_nonneg {L : ℕ} (a : Fin L → ℂ) {z : ℂ}
    (hb : ∀ i, ‖a i * z‖ ≤ 1) (hn : ∀ i, 1-a i*z ≠ 0) :
    0 ≤ (rootHerglotz a z).re := by
  rw [rootHerglotz, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => cayley_re_nonneg (hb i) (hn i)

private theorem root_denominator_ne {L : ℕ} {a : Fin L → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (i : Fin L) : 1-a i*z ≠ 0 := by
  have hlt : ‖a i*z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans_lt hz
  intro h
  have he : a i*z = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hlt
  exact (lt_irrefl _ hlt)

private theorem rootHerglotz_closed_re {L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : ∀ i, 1-a i*z ≠ 0) :
    0 ≤ (rootHerglotz a z).re := by
  apply rootHerglotz_re_nonneg a (fun i => ?_) hn
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans hz

private theorem rootHerglotz_differentiableAt {L : ℕ} (a : Fin L → ℂ) {z : ℂ}
    (hn : ∀ i, 1-a i*z ≠ 0) : DifferentiableAt ℂ (rootHerglotz a) z := by
  unfold rootHerglotz
  apply DifferentiableAt.fun_sum (fun i _ => ?_)
  exact (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => 1+a i*y) z).div (by fun_prop) (hn i)

private theorem rootHerglotz_continuousAt {L : ℕ} (a : Fin L → ℂ) {z : ℂ}
    (hn : ∀ i, 1-a i*z ≠ 0) : ContinuousAt (rootHerglotz a) z :=
  (rootHerglotz_differentiableAt a hn).continuousAt

theorem rootHerglotz_measurable {L : ℕ} (a : Fin L → ℂ) :
    Measurable (rootHerglotz a) := by
  unfold rootHerglotz
  fun_prop

private theorem rootHerglotz_atZero {L : ℕ} (a : Fin L → ℂ) : rootHerglotz a 0 = L := by
  simp [rootHerglotz]

/-- Exact mean of the transformed function on every interior circle. -/
theorem interior_tail_mean {L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    {v r : ℝ} (hv : 0 < v) (hr : r ∈ Ioo (0 : ℝ) 1) :
    circleAverage (fun z => (tailTransform v (rootHerglotz a z)).re) 0 r = (L : ℝ)/(v+L) := by
  let F : ℂ → ℂ := fun z => tailTransform v (rootHerglotz a z)
  have hF (z : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ F z := by
    have hh := rootHerglotz_differentiableAt a (root_denominator_ne ha hz)
    have hd := tailTransform_denom_ne hv (rootHerglotz_closed_re a ha hz.le
      (root_denominator_ne ha hz))
    exact hh.div ((differentiableAt_const (c := (v : ℂ))).add hh) hd
  have hcont : ContinuousOn F (closedBall 0 |r|) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt (hF z _).continuousAt
    rw [mem_closedBall_iff_norm, sub_zero, abs_of_pos hr.1] at hz
    exact hz.trans_lt hr.2
  have hmean : circleAverage F 0 r = F 0 := by
    apply circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty hcont
    intro z hz
    apply hF
    have hz' := hz.1
    rw [mem_ball_iff_norm, sub_zero, abs_of_pos hr.1] at hz'
    exact hz'.trans hr.2
  have hInt : CircleIntegrable F 0 r := by
    apply ContinuousOn.circleIntegrable hr.1.le
    simpa [abs_of_pos hr.1] using hcont.mono sphere_subset_closedBall
  change circleAverage (Complex.reCLM ∘ F) 0 r = _
  rw [Complex.reCLM.circleAverage_comp_comm hInt, hmean]
  change (tailTransform v (rootHerglotz a 0)).re = _
  rw [rootHerglotz_atZero]
  unfold tailTransform
  norm_cast

private theorem exceptional_countable {L : ℕ} (a : Fin L → ℂ) :
    {θ : ℝ | ∃ i, 1-a i*circleMap 0 1 θ = 0}.Countable := by
  classical
  have hh (i : Fin L) : {θ : ℝ | 1-a i*circleMap 0 1 θ = 0}.Countable := by
    by_cases hi : a i = 0
    · simp [hi]
    · apply ((countable_singleton (a i)⁻¹).preimage_circleMap 0 one_ne_zero).mono
      intro θ hθ
      change circleMap 0 1 θ = (a i)⁻¹
      apply (mul_eq_one_iff_eq_inv₀ hi).1
      rw [mul_comm]
      exact (sub_eq_zero.mp hθ).symm
  rw [show {θ : ℝ | ∃ i, 1-a i*circleMap 0 1 θ = 0} =
    ⋃ i, {θ : ℝ | 1-a i*circleMap 0 1 θ = 0} by ext; simp]
  exact countable_iUnion hh

private theorem circleRoot_ae {L : ℕ} (a : Fin L → ℂ) :
    ∀ᵐ θ : ℝ ∂volume, ∀ i, 1-a i*circleMap 0 1 θ ≠ 0 := by
  have h := measure_eq_zero_iff_ae_notMem.mp ((exceptional_countable a).measure_zero volume)
  filter_upwards [h] with θ hθ i hi
  exact hθ ⟨i, hi⟩

/-- The exact real mean on the boundary, even when a reflected root is on
the unit circle. Only a null set of angles has a vanishing denominator. -/
theorem boundary_tail_mean {L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) {v : ℝ} (hv : 0 < v) :
    circleAverage (fun z => (tailTransform v (rootHerglotz a z)).re) 0 1 = (L : ℝ)/(v+L) := by
  let r : ℕ → ℝ := fun n => 1 - 1/((n : ℝ)+2)
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [r]
      exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · dsimp [r]
      exact sub_lt_self _ (by positivity)
  have hrt : Tendsto r atTop (nhds 1) :=
    sub_zero (1 : ℝ) ▸ (tendsto_const_nhds.sub <| tendsto_const_nhds.div_atTop <|
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let g : ℂ → ℝ := fun z => (tailTransform v (rootHerglotz a z)).re
  have ht : Tendsto (fun n => circleAverage g 0 (r n)) atTop (nhds (circleAverage g 0 1)) := by
    unfold circleAverage
    apply Filter.Tendsto.smul tendsto_const_nhds
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · apply Eventually.of_forall
      intro n
      apply Measurable.aestronglyMeasurable
      unfold g tailTransform
      have hm := (rootHerglotz_measurable a).comp (continuous_circleMap 0 (r n)).measurable
      exact Complex.continuous_re.measurable.comp (hm.div (measurable_const.add hm))
    · apply Eventually.of_forall
      intro n
      apply ae_of_all
      intro θ hθ
      have hn : ‖circleMap 0 (r n) θ‖ < 1 := by rw [norm_circleMap_zero, abs_of_pos (hr n).1]; exact (hr n).2
      have hb := tailTransform_re_bounds hv (rootHerglotz_closed_re a ha hn.le (root_denominator_ne ha hn))
      change ‖(tailTransform v (rootHerglotz a _)).re‖ ≤ 1
      simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
    · simp
    · filter_upwards [circleRoot_ae a] with θ hn _
      have hz : ‖circleMap 0 1 θ‖ ≤ 1 := by rw [norm_circleMap_zero, abs_one]
      have hg := rootHerglotz_continuousAt a hn
      have hd := tailTransform_denom_ne hv (rootHerglotz_closed_re a ha hz hn)
      have hC : ContinuousAt g (circleMap 0 1 θ) :=
        Complex.continuous_re.continuousAt.comp (hg.div (continuousAt_const.add hg) hd)
      apply hC.tendsto.comp
      simp only [circleMap, zero_add]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).mul tendsto_const_nhds
  have he (n : ℕ) : circleAverage g 0 (r n) = (L : ℝ)/(v+L) := interior_tail_mean a ha hv (hr n)
  simp_rw [he] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

/-- The exact deterministic boundary weak-type bound used in Theorem 1.
The angular mass is the fraction of a full turn. -/
theorem rootHerglotz_boundary_tail {L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) {v : ℝ} (hv : 0 < v) :
    (∫ θ in (0 : ℝ)..2*π, {θ : ℝ | v ≤ ‖rootHerglotz a (circleMap 0 1 θ)‖}.indicator 1 θ) /
        (2*π) ≤ 2*(L : ℝ)/(v+L) := by
  let g : ℂ → ℝ := fun z => (tailTransform v (rootHerglotz a z)).re
  let E : Set ℝ := {θ : ℝ | v ≤ ‖rootHerglotz a (circleMap 0 1 θ)‖}
  have hpos : 0 < 2*π := by positivity [Real.pi_pos]
  have hmeas : MeasurableSet E :=
    measurableSet_le measurable_const ((rootHerglotz_measurable a).comp (continuous_circleMap 0 1).measurable).norm
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2*π) := intervalIntegrable_const
  have hleft : IntervalIntegrable (E.indicator (1 : ℝ → ℝ)) volume 0 (2*π) := by
    apply hone.mono_fun' ((measurable_const.indicator hmeas).aestronglyMeasurable)
    apply ae_of_all
    intro θ
    change ‖E.indicator (fun _ : ℝ => (1 : ℝ)) θ‖ ≤ 1
    by_cases hh : θ ∈ E
    · rw [Set.indicator_of_mem hh]
      change ‖(1 : ℝ)‖ ≤ 1
      simp
    · rw [Set.indicator_of_notMem hh, norm_zero]
      norm_num
  have hright : IntervalIntegrable (fun θ => g (circleMap 0 1 θ)) volume 0 (2*π) := by
    have hm := (rootHerglotz_measurable a).comp (continuous_circleMap 0 1).measurable
    have hg : Measurable (fun θ => g (circleMap 0 1 θ)) :=
      Complex.continuous_re.measurable.comp (hm.div (measurable_const.add hm))
    refine hone.mono_fun' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (circleRoot_ae a)] with θ hn
    have hz : ‖circleMap 0 1 θ‖ ≤ 1 := by rw [norm_circleMap_zero, abs_one]
    have hh := tailTransform_re_bounds hv (rootHerglotz_closed_re a ha hz hn)
    simpa [g, Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2
  have hcomp : ∀ᵐ θ : ℝ ∂volume, E.indicator (1 : ℝ → ℝ) θ ≤ 2 * g (circleMap 0 1 θ) := by
    filter_upwards [circleRoot_ae a] with θ hn
    have hz : ‖circleMap 0 1 θ‖ ≤ 1 := by rw [norm_circleMap_zero, abs_one]
    have hh := rootHerglotz_closed_re a ha hz hn
    by_cases he : θ ∈ E
    · rw [Set.indicator_of_mem he]
      have hl := half_le_tailTransform_re hv hh he
      change (1 : ℝ) ≤ 2 * (tailTransform v (rootHerglotz a (circleMap 0 1 θ))).re
      linarith
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg (by norm_num) (tailTransform_re_bounds hv hh).1
  have h := intervalIntegral.integral_mono_ae hpos.le hleft (hright.const_mul 2) hcomp
  rw [intervalIntegral.integral_const_mul] at h
  change (∫ θ in (0 : ℝ)..2*π, E.indicator (1 : ℝ → ℝ) θ)/(2*π) ≤ _
  calc
    _ ≤ 2 * ((∫ θ in (0 : ℝ)..2*π, g (circleMap 0 1 θ))/(2*π)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hpos.le
    _ = 2 * circleAverage g 0 1 := by rw [circleAverage_def, smul_eq_mul]; ring
    _ = _ := by rw [boundary_tail_mean a ha hv]; ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
