import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A two-crossing criterion for the truncated-mean order in Theorem 4.
Subtract a line through the ends of the interval of excess density. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Set MeasureTheory Filter
open scoped ENNReal

theorem truncation_chord (a b : ℝ) (t : ℝ) :
    ∃ m c : ℝ, 0 ≤ m ∧
      (∀ x ∈ Icc a b, m*x+c ≤ min x t) ∧
      (∀ x, x ∉ Ioo a b → min x t ≤ m*x+c) := by
  by_cases h : t ≤ a
  · exact ⟨0,t,le_rfl,fun x hx => by simp [min_eq_right (h.trans hx.1)],
      fun x _ => by simpa using min_le_right x t⟩
  by_cases h' : b ≤ t
  · exact ⟨1,0,zero_le_one,fun x hx => by simp [min_eq_left (hx.2.trans h')],
      fun x _ => by simpa using min_le_left x t⟩
  have hat := lt_of_not_ge h
  have htb := lt_of_not_ge h'
  have hd := sub_pos.mpr (hat.trans htb)
  let m := (t-a)/(b-a)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hat.le) hd.le
  have hm' : m ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : m * b + (a - m*a) = t := by
    have := div_mul_cancel₀ (t-a) hd.ne'
    change m * (b-a) = _ at this
    linarith
  refine ⟨m,a-m*a,hm,?_,?_⟩
  · intro x hx
    exact le_min (by nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hx.1)])
      (by linarith [mul_le_mul_of_nonneg_left hx.2 hm])
  · intro x hx
    by_cases hxa : x ≤ a
    · exact (min_le_left x t).trans (by
        linarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hxa)])
    · have hbx : b ≤ x := le_of_not_gt fun hxb => hx ⟨lt_of_not_ge hxa,hxb⟩
      exact (min_le_right x t).trans (by linarith [mul_le_mul_of_nonneg_left hbx hm])

theorem crossing_line {s : Set ℝ} (hc : Convex ℝ s) (hb : BddBelow s) (t : ℝ) :
    ∃ m c : ℝ, 0 ≤ m ∧ (∀ x ∈ s, m*x+c ≤ min x t) ∧
      (∀ x, x ∉ s → min x t ≤ m*x+c) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,t,le_rfl,by simp,fun x _ => by simpa using min_le_right x t⟩
  by_cases ha : BddAbove s
  · obtain ⟨m,c,hm,hi,ho⟩ := truncation_chord (sInf s) (sSup s) t
    have hj := (hc.isConnected hs).Ioo_csInf_csSup_subset hb ha
    exact ⟨m,c,hm,fun x hx => hi x ⟨csInf_le hb hx,le_csSup ha hx⟩,
      fun x hx => ho x (mt (@hj x) hx)⟩
  · have hj := hc.isPreconnected.Ioi_csInf_subset hb ha
    refine ⟨0,min (sInf s) t,le_rfl,?_,?_⟩
    · intro x hx
      simpa using min_le_min (csInf_le hb hx) (le_refl t)
    · intro x hx
      have hx' : x ≤ sInf s := le_of_not_gt fun h => hx (hj h)
      simpa using min_le_min hx' (le_refl t)


theorem residual_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (m c t : ℝ) :
    Integrable (fun x => min x t - (m*x+c)) μ ∧
      (∫ x, min x t - (m*x+c) ∂μ) = (∫ x, min x t ∂μ) - (m*(∫ x, x ∂μ)+c) := by
  have ht : Integrable (fun x => min x t) μ := hi.inf (integrable_const _)
  have hm : Integrable (fun x => m*x) μ := hi.const_mul m
  have hl : Integrable (fun x => m*x+c) μ := hm.add (integrable_const _)
  refine ⟨ht.sub hl,?_⟩
  rw [integral_sub ht hl,integral_add hm (integrable_const _),integral_const_mul]
  simp

/-- If the first law has larger mean and its density exceeds that of the
second law on one interval, it dominates all truncated-mean tests. -/
theorem density_crossing_order {f g : ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity f)] [IsProbabilityMeasure (volume.withDensity g)]
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ᵐ x ∂volume, f x < ∞) (hg' : ∀ᵐ x ∂volume, g x < ∞)
    (hi : Integrable id (volume.withDensity f)) (hj : Integrable id (volume.withDensity g))
    (hm : (∫ x, x ∂volume.withDensity g) ≤ ∫ x, x ∂volume.withDensity f)
    {s : Set ℝ} (hc : Convex ℝ s) (hb : BddBelow s)
    (hs : ∀ᵐ x ∂volume, x ∈ s ↔ (g x).toReal < (f x).toReal) (t : ℝ) :
    (∫ x, min x t ∂volume.withDensity g) ≤ ∫ x, min x t ∂volume.withDensity f := by
  obtain ⟨a,c,ha,h₁,h₂⟩ := crossing_line hc hb t
  obtain ⟨hi',he₁⟩ := residual_integral hi a c t
  obtain ⟨hj',he₂⟩ := residual_integral hj a c t
  let w := fun x => min x t - (a*x+c)
  have hw : (∫ x, w x ∂volume.withDensity g) ≤ ∫ x, w x ∂volume.withDensity f := by
    rw [integral_withDensity_eq_integral_toReal_smul hg hg',
      integral_withDensity_eq_integral_toReal_smul hf hf']
    refine integral_mono_ae ((integrable_withDensity_iff_integrable_smul' hg hg').mp hj')
      ((integrable_withDensity_iff_integrable_smul' hf hf').mp hi') ?_
    filter_upwards [hs] with x hx
    by_cases hx' : x ∈ s
    · exact mul_le_mul_of_nonneg_right (hx.mp hx').le (sub_nonneg.mpr (h₁ x hx'))
    · exact mul_le_mul_of_nonpos_right (le_of_not_gt (mt hx.mpr hx')) (sub_nonpos.mpr (h₂ x hx'))
  unfold w at hw
  rw [he₁,he₂] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hm ha]


/-- A strict density deficit near zero precludes the reverse order.
Subtract the common constant t before integrating. -/
theorem density_deficit_at_zero {f g : ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity f)] [IsProbabilityMeasure (volume.withDensity g)]
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ᵐ x ∂volume, f x < ∞) (hg' : ∀ᵐ x ∂volume, g x < ∞)
    (hi : Integrable id (volume.withDensity f)) (hj : Integrable id (volume.withDensity g))
    (hn : ∀ x < 0, f x = g x) {t : ℝ} (ht : 0 < t)
    (hs : ∀ x ∈ Ioo 0 t, (f x).toReal < (g x).toReal) :
    (∫ x, min x t ∂volume.withDensity g) < ∫ x, min x t ∂volume.withDensity f := by
  obtain ⟨hi',he₁⟩ := residual_integral hi 0 t t
  obtain ⟨hj',he₂⟩ := residual_integral hj 0 t t
  let w := fun x => min x t - (0*x+t)
  let F := fun x => (f x).toReal • w x
  let G := fun x => (g x).toReal • w x
  have hF : Integrable F volume := (integrable_withDensity_iff_integrable_smul' hf hf').mp hi'
  have hG : Integrable G volume := (integrable_withDensity_iff_integrable_smul' hg hg').mp hj'
  have hpos (x : ℝ) (hx : x ∈ Ioo 0 t) : 0 < F x - G x := by
    exact sub_pos.mpr (mul_lt_mul_of_neg_right (hs x hx)
      (show w x < 0 by simp [w,min_eq_left hx.2.le,hx.2]))
  have hnn : 0 ≤ᵐ[volume] fun x => F x - G x := by
    filter_upwards [volume.ae_ne 0] with x hx
    rcases lt_or_gt_of_ne hx with hx|hx
    · simp [F,G,hn x hx]
    · rcases lt_or_ge x t with hxt|hxt
      · exact (hpos x ⟨hx,hxt⟩).le
      · simp [F,G,w,min_eq_right hxt]
  have hstrict := (integral_pos_iff_support_of_nonneg_ae hnn (hF.sub hG)).mpr
    (((Measure.measure_Ioo_pos volume).mpr ht).trans_le
      (measure_mono (fun x hx => (hpos x hx).ne')))
  rw [integral_sub hF hG] at hstrict
  rw [integral_withDensity_eq_integral_toReal_smul hf hf'] at he₁
  rw [integral_withDensity_eq_integral_toReal_smul hg hg'] at he₂
  change (∫ x, F x) = _ at he₁
  change (∫ x, G x) = _ at he₂
  linarith only [he₁,he₂,hstrict]


run_cmd do
  for result in #[``truncation_chord, ``crossing_line, ``residual_integral, ``density_crossing_order, ``density_deficit_at_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
