import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Gaussian-mixture divergence in the average-error converse. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable abbrev nullNormal := gaussianReal 0 1
noncomputable def shiftRatio (a x : ℝ) : ℝ := exp (a*x-a^2/2)
noncomputable def mixRatio (m a x : ℝ) : ℝ := 1-m + m*shiftRatio a x
noncomputable def phiMu (m a : ℝ) : ℝ :=
  ∫ x, mixRatio m a x * log (mixRatio m a x) ∂nullNormal

variable {m a b : ℝ}

@[fun_prop] theorem shiftRatio_continuous (a : ℝ) : Continuous (shiftRatio a) := by
  unfold shiftRatio; fun_prop

@[fun_prop] theorem mixRatio_continuous (m a : ℝ) : Continuous (mixRatio m a) := by
  unfold mixRatio; fun_prop

theorem mixRatio_pos (hm : m ∈ Ioc 0 1) (a x : ℝ) : 0 < mixRatio m a x :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr hm.2) (mul_pos hm.1 (exp_pos _))

theorem shiftRatio_lp (a : ℝ) : MemLp (shiftRatio a) 2 nullNormal := by
  apply (memLp_two_iff_integrable_sq (shiftRatio_continuous a).aestronglyMeasurable).mpr
  have he (x : ℝ) : shiftRatio a x ^ 2 = exp (2*a*x) * exp (-a^2) := by
    unfold shiftRatio
    rw [sq, ← exp_add, ← exp_add]
    congr 1; ring
  simp_rw [he]
  exact (integrable_exp_mul_gaussianReal _).mul_const _

theorem mixRatio_lp (m a : ℝ) : MemLp (mixRatio m a) 2 nullNormal :=
  (memLp_const (1-m)).add ((shiftRatio_lp a).const_mul m)

theorem logMix_lp (hm : m ∈ Ioc 0 1) (a : ℝ) (u : ℝ := 0) :
    MemLp (fun x => log (mixRatio m a x)) 2 (gaussianReal u 1) := by
  have hi : MemLp (fun x : ℝ => a*x-a^2/2) 2 (gaussianReal u 1) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul a).sub (memLp_const _)
  refine hi.abs.mono' ((mixRatio_continuous m a).log fun x => (mixRatio_pos hm a x).ne').aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  change ‖log (mixRatio m a x)‖ ≤ |a*x-a^2/2|
  rw [Real.norm_eq_abs]
  have hp := mixRatio_pos hm a x
  have hl : log (shiftRatio a x) = a*x-a^2/2 := log_exp _
  apply abs_le.mpr
  rcases le_total (shiftRatio a x) 1 with h|h
  · have h₁ : shiftRatio a x ≤ mixRatio m a x := by unfold mixRatio; nlinarith [hm.2]
    have h₂ : mixRatio m a x ≤ 1 := by unfold mixRatio; nlinarith [hm.1]
    exact ⟨(neg_abs_le _).trans (hl ▸ log_le_log (exp_pos _) h₁),
      (log_nonpos hp.le h₂).trans (abs_nonneg _)⟩
  · have h₁ : 1 ≤ mixRatio m a x := by unfold mixRatio; nlinarith [hm.1]
    have h₂ : mixRatio m a x ≤ shiftRatio a x := by unfold mixRatio; nlinarith [hm.2]
    exact ⟨(neg_nonpos.mpr (abs_nonneg _)).trans (log_nonneg h₁),
      (log_le_log hp h₂).trans (hl.le.trans (le_abs_self _))⟩

theorem phi_integrable (hm : m ∈ Ioc 0 1) (a : ℝ) :
    Integrable (fun x => mixRatio m a x * log (mixRatio m a x)) nullNormal :=
  (mixRatio_lp m a).integrable_mul (logMix_lp hm a)

/-- Exponential tilting is translation of the null observation. -/
theorem shift_integral (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, shiftRatio a x * f x ∂nullNormal) = ∫ x, f (x+a) ∂nullNormal := by
  have he (x : ℝ) : gaussianPDFReal 0 1 x * shiftRatio a x = gaussianPDFReal a 1 x := by
    unfold gaussianPDFReal shiftRatio
    rw [mul_assoc, ← exp_add]
    simp only [NNReal.coe_one]
    congr 2; ring
  have hl : (nullNormal.map (· + a)) = gaussianReal a 1 := by
    unfold nullNormal
    rw [gaussianReal_map_add_const, zero_add]
  rw [← integral_map (μ := nullNormal) (show Measurable (· + a) by fun_prop).aemeasurable
    hf.aestronglyMeasurable, hl]
  unfold nullNormal
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← mul_assoc, he]

theorem shift_mean (a : ℝ) : (∫ x, shiftRatio a x ∂nullNormal) = 1 := by
  simpa using shift_integral a (f := fun _ => 1) measurable_const

theorem mix_mean (m a : ℝ) : (∫ x, mixRatio m a x ∂nullNormal) = 1 := by
  unfold mixRatio
  rw [integral_add (integrable_const _) (((shiftRatio_lp a).integrable (by norm_num)).const_mul _),
    integral_const, integral_const_mul, shift_mean]
  simp

private theorem strict_integral {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f nullNormal) (hgi : Integrable g nullNormal)
    (hle : ∀ x, f x ≤ g x) {x : ℝ} (hlt : f x < g x) :
    (∫ x, f x ∂nullNormal) < ∫ x, g x ∂nullNormal := by
  have : Measure.IsOpenPosMeasure nullNormal :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).isOpenPosMeasure
  have h := integral_pos_of_integrable_nonneg_ne_zero (x := x)
    (hg.sub hf) (hgi.sub hfi) (fun y => sub_nonneg.mpr (hle y)) (sub_pos.mpr hlt).ne'
  rw [integral_sub' hgi hfi] at h
  exact sub_pos.mp h


private theorem mix_integral {f : ℝ → ℝ} (m a : ℝ)
    (hc : Continuous f) (hf : MemLp f 2 nullNormal) :
    (∫ x, mixRatio m a x * f x ∂nullNormal) =
      (1-m)*(∫ x, f x ∂nullNormal) + m*(∫ x, f (x+a) ∂nullNormal) := by
  have he (x : ℝ) : mixRatio m a x * f x = (1-m)*f x + m*(shiftRatio a x * f x) := by
    unfold mixRatio; ring
  simp_rw [he]
  have hi : Integrable (fun x => shiftRatio a x * f x) nullNormal := (shiftRatio_lp a).integrable_mul hf
  rw [integral_add ((hf.integrable (by norm_num)).const_mul _)
    (hi.const_mul _),
    integral_const_mul, integral_const_mul, shift_integral a hc.measurable]

theorem mix_cross (m a b : ℝ) :
    (∫ x, mixRatio m a x * log (shiftRatio b x) ∂nullNormal) = m*a*b - b^2/2 := by
  have hi : MemLp (fun x : ℝ => x) 2 nullNormal := memLp_id_gaussianReal' 2 (by norm_num)
  have ht : MemLp (fun x : ℝ => b*x-b^2/2) 2 nullNormal :=
    (hi.const_mul b).sub (memLp_const _)
  have he (t : ℝ) : (∫ x, b*(x+t)-b^2/2 ∂nullNormal) = b*t-b^2/2 := by
    have h := hi.integrable (by norm_num)
    have ha : Integrable (fun x => x+t) nullNormal := h.add (integrable_const _)
    rw [integral_sub (ha.const_mul _) (integrable_const _), integral_const_mul,
      integral_add h (integrable_const _)]
    simp [nullNormal, integral_id_gaussianReal]
  unfold shiftRatio
  simp_rw [log_exp]
  rw [mix_integral m a (by fun_prop) ht, he a, show (∫ x, b*x-b^2/2 ∂nullNormal) = b*0-b^2/2
      by simpa using he 0]
  ring

private theorem strict_test (hm : m ∈ Ioc 0 1) (a : ℝ) {q : ℝ → ℝ}
    (hc : Continuous q) (hp : ∀ x, 0 < q x) (hq : Integrable q nullNormal)
    (hn : (∫ x, q x ∂nullNormal) = 1) (hi : MemLp (fun x => log (q x)) 2 nullNormal)
    {z : ℝ} (hne : q z ≠ mixRatio m a z) :
    (∫ x, mixRatio m a x * log (q x) ∂nullNormal) < phiMu m a := by
  let p := mixRatio m a
  have hpi := (mixRatio_lp m a).integrable (by norm_num)
  have hci : Integrable (fun x => mixRatio m a x * log (q x)) nullNormal := (mixRatio_lp m a).integrable_mul hi
  have hc' : Continuous (fun x => log (q x)) := hc.log (fun x => (hp x).ne')
  have hlef : Integrable (fun x => p x * log (q x) + p x - q x) nullNormal :=
    (hci.add hpi).sub hq
  have h : (∫ x, p x * log (q x) + p x - q x ∂nullNormal) < phiMu m a := by
    refine strict_integral (x := z) (by unfold p; fun_prop)
      (Real.continuous_mul_log.comp (mixRatio_continuous m a)) hlef (phi_integrable hm a) ?_ ?_
    · intro x
      have hpx := mixRatio_pos hm a x
      have h := mul_le_mul_of_nonneg_right
        (log_le_sub_one_of_pos (div_pos (hp x) hpx)) hpx.le
      rw [log_div (hp x).ne' hpx.ne', sub_mul _ 1, div_mul_cancel₀ _ hpx.ne'] at h
      unfold p
      linarith
    · have hpx := mixRatio_pos hm a z
      have h := mul_lt_mul_of_pos_right
        (log_lt_sub_one_of_pos (div_pos (hp z) hpx)
          (mt (div_eq_one_iff_eq hpx.ne').mp hne)) hpx
      rw [log_div (hp z).ne' hpx.ne', sub_mul _ 1, div_mul_cancel₀ _ hpx.ne'] at h
      unfold p
      linarith
  have hadd : Integrable (fun x => p x * log (q x) + p x) nullNormal := hci.add hpi
  unfold p at h hadd
  rw [integral_sub hadd hq, integral_add hci hpi, mix_mean, hn, add_sub_cancel_right] at h
  exact h

theorem phi_one (a : ℝ) : phiMu 1 a = a^2/2 := by
  unfold phiMu
  have h := mix_cross 1 a a
  simp only [mixRatio, sub_self, one_mul, zero_add] at h ⊢
  linarith


theorem phi_zero (m : ℝ) : phiMu m 0 = 0 := by
  simp [phiMu, mixRatio, shiftRatio]

/-- Strict quadratic brackets via tilted Gaussian comparison and strict convexity. -/
theorem phi_strict (hm : m ∈ Ioo 0 1) (ha : 0 < a) :
    m^2*a^2/2 < phiMu m a ∧ phiMu m a < m*a^2/2 := by
  have hm' : m ∈ Ioc 0 1 := ⟨hm.1,hm.2.le⟩
  constructor
  · have hi : MemLp (fun x => log (shiftRatio (m*a) x)) 2 nullNormal := by
      simp_rw [shiftRatio, log_exp]
      exact ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _).sub (memLp_const _)
    have hne : shiftRatio (m*a) (a/2) ≠ mixRatio m a (a/2) := by
      have he : mixRatio m a (a/2) = 1 := by
        simp [mixRatio, shiftRatio, show a*(a/2)-a^2/2 = 0 by ring]
      rw [he]
      apply ne_of_gt
      apply Real.one_lt_exp_iff.mpr
      nlinarith only [mul_pos (mul_pos hm.1 (sub_pos.mpr hm.2)) (sq_pos_of_pos ha)]
    have h := strict_test hm' a (shiftRatio_continuous (m*a)) (fun _ => exp_pos _)
      ((shiftRatio_lp _).integrable (by norm_num)) (shift_mean _) hi hne
    rw [mix_cross] at h
    linarith
  · have he : mixRatio 1 a = shiftRatio a := by ext x; simp [mixRatio]
    have hi := phi_integrable (m := 1) (by simp) a
    rw [he] at hi
    have hc := Real.continuous_mul_log.comp (shiftRatio_continuous a)
    have hf : Continuous (fun x => m * (shiftRatio a x * log (shiftRatio a x))) :=
      continuous_const.mul hc
    have h : phiMu m a < ∫ x, m * (shiftRatio a x * log (shiftRatio a x)) ∂nullNormal := by
      refine strict_integral (x := 0) (Real.continuous_mul_log.comp (mixRatio_continuous m a))
        hf (phi_integrable hm' a) (hi.const_mul _) ?_ ?_
      · intro x
        have h := Real.convexOn_mul_log.2 (show (1:ℝ) ∈ Ici 0 by simp)
          (show shiftRatio a x ∈ Ici 0 from (exp_pos _).le)
          (sub_nonneg.mpr hm.2.le) hm.1.le (sub_add_cancel 1 m)
        simpa [smul_eq_mul, mixRatio] using h
      · have hn : 1 ≠ shiftRatio a 0 := ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith))
        have h := Real.strictConvexOn_mul_log.2 (show (1:ℝ) ∈ Ici 0 by simp)
          (show shiftRatio a 0 ∈ Ici 0 from (exp_pos _).le) hn
          (sub_pos.mpr hm.2) hm.1 (sub_add_cancel 1 m)
        simpa [smul_eq_mul, mixRatio] using h
    have h1 := phi_one a
    unfold phiMu at h1
    rw [he] at h1
    rw [integral_const_mul, h1] at h
    linarith

theorem phi_bounds (hm : m ∈ Ioc 0 1) (ha : 0 ≤ a) :
    m^2*a^2/2 ≤ phiMu m a ∧ phiMu m a ≤ m*a^2/2 := by
  rcases ha.eq_or_lt with h|h
  · subst a; simp [phi_zero]
  rcases hm.2.eq_or_lt with h1|h1
  · subst m; simp [phi_one]
  have hp := phi_strict ⟨hm.1,h1⟩ h
  exact ⟨hp.1.le,hp.2.le⟩

theorem phi_strictMono (hm : m ∈ Ioc 0 1) : StrictMonoOn (phiMu m) (Ici 0) := by
  intro b hb a _ hba
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hn : mixRatio m b 0 ≠ mixRatio m a 0 := by
    have h : 0 ≤ b := hb
    unfold mixRatio shiftRatio
    exact ne_of_gt (add_lt_add_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by nlinarith)) hm.1) _)
  have h := strict_test hm a (mixRatio_continuous m b) (mixRatio_pos hm b)
    ((mixRatio_lp m b).integrable (by norm_num)) (mix_mean _ _) (logMix_lp hm b) hn
  have hc := (mixRatio_continuous m b).log (fun x => (mixRatio_pos hm b x).ne')
  have hi (t : ℝ) : Integrable (fun x => log (mixRatio m b (x+t))) nullNormal := by
    have ht : Integrable (fun x => log (mixRatio m b x)) (nullNormal.map (· + t)) := by
      unfold nullNormal
      rw [gaussianReal_map_add_const, zero_add]
      exact (logMix_lp hm b t).integrable (by norm_num)
    exact ht.comp_aemeasurable (by fun_prop)
  refine lt_of_le_of_lt ?_ h
  unfold phiMu
  rw [mix_integral m b hc (logMix_lp hm b), mix_integral m a hc (logMix_lp hm b)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono (hi b) (hi a) ?_) hm.1.le)
  intro x
  apply Real.log_le_log (mixRatio_pos hm _ _)
  unfold mixRatio shiftRatio
  have h0 : 0 ≤ b := hb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hm.1.le)


/-- A single local Gaussian-integrable envelope works jointly in both parameters. -/
theorem phi_continuous : ContinuousOn (fun p : ℝ × ℝ => phiMu p.1 p.2)
    (Ioc 0 1 ×ˢ Ici 0) := by
  intro p hp
  let A := p.2 + 1
  let g := fun x : ℝ => 2 + exp (A*x)
  have hg : MemLp g 2 nullNormal := by
    have he : MemLp (fun x => exp (A*x)) 2 nullNormal := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      have heq (x : ℝ) : exp (A*x)^2 = exp (2*A*x) := by
        rw [sq, ← exp_add]; congr 1; ring
      simp_rw [heq]
      exact integrable_exp_mul_gaussianReal _
    exact (memLp_const _).add he
  have hlim : ∀ᶠ q : ℝ × ℝ in 𝓝[Ioc 0 1 ×ˢ Ici 0] p, q.2 < A :=
    (continuous_snd.continuousWithinAt (x := p) (s := Ioc 0 1 ×ˢ Ici 0)).eventually
      (gt_mem_nhds (by unfold A; linarith))
  let F := fun (q : ℝ × ℝ) x => mixRatio q.1 q.2 x * log (mixRatio q.1 q.2 x)
  refine tendsto_integral_filter_of_dominated_convergence (μ := nullNormal)
    (F := F) (f := F p) (fun x => 1 + g x ^ 2) ?_ ?_ ((integrable_const 1).add hg.integrable_sq) ?_
  · exact Eventually.of_forall fun q =>
      (Real.continuous_mul_log.comp (mixRatio_continuous q.1 q.2)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hlim] with q hq hqA
    refine Filter.Eventually.of_forall fun x => ?_
    have hm : q.1 ∈ Ioc 0 1 := hq.1
    have ha : 0 ≤ q.2 := hq.2
    have he : shiftRatio q.2 x ≤ 1 + exp (A*x) := by
      rcases le_total x 0 with hx|hx
      · exact (exp_le_one_iff.mpr (by nlinarith : q.2*x-q.2^2/2 ≤ 0)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · exact (exp_le_exp.mpr (by nlinarith : q.2*x-q.2^2/2 ≤ A*x)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hp' := mixRatio_pos hm q.2 x
    have hu : mixRatio q.1 q.2 x ≤ g x := by
      unfold g mixRatio
      have h := mul_le_of_le_one_left (show 0 ≤ shiftRatio q.2 x from (exp_pos _).le) hm.2
      linarith [hm.1]
    unfold F
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [self_sub_one_le_mul_log hp'.le, sq_nonneg (g x)],
      by nlinarith [pow_le_pow_left₀ hp'.le hu 2,
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp') hp'.le]⟩
  · refine Filter.Eventually.of_forall fun x => ?_
    have h : Continuous (fun q : ℝ × ℝ => mixRatio q.1 q.2 x) := by
      unfold mixRatio shiftRatio; fun_prop
    exact (Real.continuous_mul_log.comp h).continuousWithinAt


run_cmd do
  for result in #[``shiftRatio_continuous, ``mixRatio_continuous, ``mixRatio_pos, ``shiftRatio_lp, ``mixRatio_lp, ``logMix_lp, ``phi_integrable, ``shift_integral, ``shift_mean, ``mix_mean, ``mix_cross, ``phi_one, ``phi_zero, ``phi_strict, ``phi_bounds, ``phi_strictMono, ``phi_continuous] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
