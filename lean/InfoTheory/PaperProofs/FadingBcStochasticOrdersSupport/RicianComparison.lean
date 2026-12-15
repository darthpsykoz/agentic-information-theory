import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianDensity

/-! Tail and small-gain obstructions for Rician channel orders. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

variable {K₁ K₂ r₁ r₂ : ℝ}

theorem rician_mean_parameter {K m : ℝ} (hk : 0 ≤ K) (hm : 0 < m) :
    Integrable id (ricianMeasure K ((K+1)/m)) ∧
    (∫ x, x ∂ricianMeasure K ((K+1)/m)) = m := by
  obtain ⟨hi,he⟩ := rician_mean hk (div_pos (show 0 < K+1 by positivity) hm)
  exact ⟨hi,he.trans (by field_simp)⟩

theorem rician_deficit (hk₁ : 0 ≤ K₁) (hk₂ : 0 ≤ K₂)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : r₁ * Real.exp (-K₁) < r₂ * Real.exp (-K₂)) :
    ∃ t > 0, (∫ x, min x t ∂ricianMeasure K₂ r₂) < ∫ x, min x t ∂ricianMeasure K₁ r₁ := by
  have : IsProbabilityMeasure (volume.withDensity (ricianPDF K₁ r₁)) :=
    rician_probability hk₁ hr₁
  have : IsProbabilityMeasure (volume.withDensity (ricianPDF K₂ r₂)) :=
    rician_probability hk₂ hr₂
  rw [← ricianDensity_zero,← ricianDensity_zero K₂] at h
  have he : ∀ᶠ x in 𝓝 (0:ℝ), ricianDensity K₁ r₁ x < ricianDensity K₂ r₂ x :=
    (continuous_ricianDensity _ _).continuousAt.eventually_lt
      (continuous_ricianDensity _ _).continuousAt h
  obtain ⟨l,t,ht,hs⟩ := he.exists_Ioo_subset
  refine ⟨t,ht.2,density_deficit_at_zero (measurable_ricianPDF _ _) (measurable_ricianPDF _ _)
    (finite_ricianPDF _ _) (finite_ricianPDF _ _) (rician_mean hk₁ hr₁).1
    (rician_mean hk₂ hr₂).1 (fun x hx => by simp [ricianPDF,not_le.mpr hx]) ht.2 ?_⟩
  intro x hx
  rw [ricianPDF_real hk₁ hr₁ hx.1.le,ricianPDF_real hk₂ hr₂ hx.1.le]
  exact hs ⟨ht.1.trans hx.1,hx.2⟩

theorem rician_tail_pos {K r b : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (hb : 0 < b) :
    0 < ricianMeasure K r (Ioi b) := by
  rw [ricianMeasure,withDensity_apply _ measurableSet_Ioi,
    setLIntegral_pos_iff (measurable_ricianPDF _ _)]
  refine (Measure.measure_Ioi_pos volume b).trans_le (measure_mono ?_)
  intro x hx
  have hp := hb.trans hx
  refine ⟨?_,hx⟩
  rw [Function.mem_support,ricianPDF,ite_eq_left hp.le]
  exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (by positivity)
    (ricianDensity_lower hk hr hp.le))).ne'

theorem rician_tail_ratio (hk₁ : 0 ≤ K₁) (hk₂ : 0 ≤ K₂)
    (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    ∃ b > 0, ∀ x > b, (ricianPDF K₁ r₁ x).toReal ≤ (1/2:ℝ) * (ricianPDF K₂ r₂ x).toReal := by
  let δ := (r₁-r₂)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hr)
  let C := -K₁ + K₁*r₁/δ + K₂
  have hr₁ := hr₂.trans hr
  have ht : Tendsto (fun x : ℝ => r₁*Real.exp C * Real.exp (-(δ*x))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hd)).const_mul (r₁*Real.exp C)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (ht.eventually_lt_const
    (show 0 < (1/2:ℝ)*r₂ by positivity))
  refine ⟨max b 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx
  have hp : 0 ≤ x := (zero_le_one.trans (le_max_right _ _)).trans hx.le
  rw [ricianPDF_real hk₁ hr₁ hp,ricianPDF_real hk₂ hr₂ hp]
  apply (ricianDensity_upper hk₁ hr₁ hp hd).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ricianDensity_lower hk₂ hr₂ hp) (by norm_num))
  have hh := mul_le_mul_of_nonneg_right (hb x ((le_max_left _ _).trans hx.le)).le
    (Real.exp_nonneg (-K₂-r₂*x))
  rw [mul_assoc, mul_assoc r₁, ← Real.exp_add, ← Real.exp_add,
    mul_assoc (1/2:ℝ)] at hh
  convert hh using 3
  unfold C δ
  ring


theorem rician_reverse_laplace (hk₁ : 0 ≤ K₁) (hk₂ : 0 ≤ K₂)
    (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    ∀ᶠ u : ℝ in atTop, (∫ x, reverseProbe u x ∂ricianMeasure K₁ r₁) <
      ∫ x, reverseProbe u x ∂ricianMeasure K₂ r₂ := by
  obtain ⟨b,hb,ht⟩ := rician_tail_ratio hk₁ hk₂ hr₂ hr
  have : IsProbabilityMeasure (volume.withDensity (ricianPDF K₁ r₁)) :=
    rician_probability hk₁ (hr₂.trans hr)
  have : IsProbabilityMeasure (volume.withDensity (ricianPDF K₂ r₂)) :=
    rician_probability hk₂ hr₂
  exact reverseProbe_separation hb (measurable_ricianPDF _ _) (measurable_ricianPDF _ _)
    (finite_ricianPDF _ _) (finite_ricianPDF _ _) ht
    (ENNReal.toReal_pos (rician_tail_pos hk₂ hr₂ (by positivity : 0 < b+1)).ne'
      (measure_ne_top _ _))

theorem rician_survival_failure (hk₁ : 0 ≤ K₁) (hk₂ : 0 ≤ K₂)
    (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    ∃ t ≥ 0, ricianMeasure K₁ r₁ (Ioi t) < ricianMeasure K₂ r₂ (Ioi t) := by
  obtain ⟨b,hb,ht⟩ := rician_tail_ratio hk₁ hk₂ hr₂ hr
  have : IsProbabilityMeasure (ricianMeasure K₂ r₂) := rician_probability hk₂ hr₂
  have hp := rician_tail_pos hk₂ hr₂ hb
  have hu : ricianMeasure K₁ r₁ (Ioi b) ≤
      ENNReal.ofReal (1/2:ℝ) * ricianMeasure K₂ r₂ (Ioi b) := by
    rw [ricianMeasure,ricianMeasure,withDensity_apply _ measurableSet_Ioi,
      withDensity_apply _ measurableSet_Ioi,← lintegral_const_mul _ (measurable_ricianPDF _ _)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (finite_ricianPDF K₁ r₁),
      ae_restrict_of_ae (finite_ricianPDF K₂ r₂)] with x hx hf hg
    have hh := ENNReal.ofReal_le_ofReal (ht x hx)
    rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),ENNReal.ofReal_toReal hf.ne,
      ENNReal.ofReal_toReal hg.ne] at hh
  have hh := ENNReal.mul_lt_mul_right hp.ne' (measure_ne_top _ _)
    (show ENNReal.ofReal (1/2:ℝ) < 1 by norm_num)
  exact ⟨b,hb.le,hu.trans_lt (by simpa [mul_comm] using hh)⟩


theorem rician_log_moment {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) :
    Integrable (fun x : ℝ => max (Real.log (1/x)) 0) (ricianMeasure K r) := by
  let d := r/2
  have hd : 0 < d := half_pos hr
  let A := 2*Real.exp (-K + K*r/d)
  have hA : 0 < A := by unfold A; positivity
  have hbound (x : ℝ) (hx : 0 ≤ x) : (ricianPDF K r x).toReal ≤
      A * (gammaPDF 1 d x).toReal := by
    rw [ricianPDF_real hk hr hx,gamma_density_real zero_lt_one hd]
    apply (ricianDensity_upper hk hr hx hd).trans_eq
    simp only [gammaPDFReal,hx,ite_true,Real.rpow_one,Real.Gamma_one,div_one,sub_self,
      Real.rpow_zero,mul_one,show r-d=d by unfold d; ring]
    rw [sub_eq_add_neg,Real.exp_add]
    unfold A d
    ring
  have hi := ((integrable_withDensity_iff_integrable_smul' (gamma_density_measurable 1 d)
    (gamma_density_finite _ _)).mp (gamma_log_moment zero_lt_one hd)).const_mul A
  rw [ricianMeasure,integrable_withDensity_iff_integrable_smul' (measurable_ricianPDF K r)
    (finite_ricianPDF K r)]
  have hmeas : Measurable (fun x : ℝ => max (Real.log (1/x)) 0) := by fun_prop
  refine hi.mono' (((measurable_ricianPDF K r).ennreal_toReal.mul hmeas).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [smul_eq_mul,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (le_max_right _ _)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  by_cases hx : 0 ≤ x
  · exact hbound x hx
  · simp [ricianPDF,hx,gammaPDF_of_neg (lt_of_not_ge hx)]


run_cmd do
  for result in #[``rician_mean_parameter, ``rician_deficit, ``rician_tail_pos, ``rician_tail_ratio, ``rician_reverse_laplace, ``rician_survival_failure, ``rician_log_moment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
