import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NakagamiTruncation

/-! Reverse Laplace comparison by domination of the density in the upper tail.
The same test works for any pair having the requisite upper-tail separation. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

def reverseProbe (u s : ℝ) := if 0 < s then Real.exp (-u/s) else 0

theorem reverseProbe_nonneg (u s : ℝ) : 0 ≤ reverseProbe u s := by
  unfold reverseProbe
  split <;> positivity

theorem reverseProbe_integrable {u : ℝ} (hu : 0 ≤ u) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (reverseProbe u) μ := by
  have hm : Measurable (reverseProbe u) :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (reverseProbe_nonneg _ _)]
  unfold reverseProbe
  split
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
      (by positivity))
  · norm_num

theorem reverseProbe_lower {u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.real (Ioi b) * Real.exp (-u/b) ≤ ∫ x, reverseProbe u x ∂μ := by
  have hi := reverseProbe_integrable hu μ
  apply le_trans _ (setIntegral_le_integral (s := Ioi b) hi
    (Eventually.of_forall (reverseProbe_nonneg _)))
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Ioi
  intro x hx
  have hp := hb.trans hx
  rw [reverseProbe,ite_eq_left hp,Real.exp_le_exp,neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left hu hb hx.le)

theorem reverseProbe_upper {u b : ℝ} (hu : 0 ≤ u) (_hb : 0 < b)
    {f g : ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity f)] [IsProbabilityMeasure (volume.withDensity g)]
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ᵐ x ∂volume, f x < ∞) (hg' : ∀ᵐ x ∂volume, g x < ∞)
    (h : ∀ x > b, (f x).toReal ≤ (1/2:ℝ) * (g x).toReal) :
    (∫ x, reverseProbe u x ∂volume.withDensity f) ≤ Real.exp (-u/b) +
      (1/2:ℝ) * ∫ x, reverseProbe u x ∂volume.withDensity g := by
  let c := Real.exp (-u/b)
  have he : (∫ _ : ℝ, c ∂volume.withDensity f) = Real.exp (-u/b) := by simp [c]
  rw [← he,← integral_const_mul]
  have hi := reverseProbe_integrable hu (volume.withDensity f)
  have hj := (reverseProbe_integrable hu (volume.withDensity g)).const_mul (1/2:ℝ)
  rw [integral_withDensity_eq_integral_toReal_smul hf hf',
    integral_withDensity_eq_integral_toReal_smul hf hf',
    integral_withDensity_eq_integral_toReal_smul hg hg']
  have hi' := (integrable_withDensity_iff_integrable_smul' hf hf').mp hi
  have hc' := (integrable_withDensity_iff_integrable_smul' hf hf').mp (integrable_const c)
  have hj' := (integrable_withDensity_iff_integrable_smul' hg hg').mp hj
  rw [← integral_add hc' hj']
  apply integral_mono hi' (hc'.add hj')
  intro x
  simp only [Pi.add_apply,smul_eq_mul]
  have hn := reverseProbe_nonneg u x
  have hcn : 0 < c := Real.exp_pos _
  rcases le_or_gt x b with hx|hx
  · have hl : reverseProbe u x ≤ c := by
      unfold reverseProbe c
      split
      · rename_i hp
        rw [Real.exp_le_exp,neg_div,neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hu hp hx)
      · positivity
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hl ENNReal.toReal_nonneg)
      (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_right (h x hx) hn).trans_eq (by ring)


theorem reverseProbe_separation {b : ℝ} (hb : 0 < b)
    {f g : ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (volume.withDensity f)] [IsProbabilityMeasure (volume.withDensity g)]
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ᵐ x ∂volume, f x < ∞) (hg' : ∀ᵐ x ∂volume, g x < ∞)
    (h : ∀ x > b, (f x).toReal ≤ (1/2:ℝ) * (g x).toReal)
    (hp : 0 < (volume.withDensity g).real (Ioi (b+1))) :
    ∀ᶠ u : ℝ in atTop, (∫ x, reverseProbe u x ∂volume.withDensity f) <
      ∫ x, reverseProbe u x ∂volume.withDensity g := by
  have hd : 0 < b⁻¹ - (b+1)⁻¹ :=
    sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt hb (lt_add_one b))
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
  filter_upwards [eventually_ge_atTop 0,ht.eventually_lt_const (half_pos hp)] with u hu he
  have he' : Real.exp (-u/b) < ((volume.withDensity g).real (Ioi (b+1))/2) *
      Real.exp (-u/(b+1)) := by
    rw [← div_lt_iff₀ (Real.exp_pos _),← Real.exp_sub]
    convert he using 2
    simp only [Function.comp_apply,id_eq,div_eq_mul_inv]
    ring
  have hlo := reverseProbe_lower hu (show 0 < b+1 by positivity) (volume.withDensity g)
  have hhi := reverseProbe_upper hu hb hf hg hf' hg' h
  linarith only [he',hlo,hhi]

theorem gamma_reverse_laplace {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    ∀ᶠ u : ℝ in atTop, (∫ x, reverseProbe u x ∂gammaMeasure a₁ r₁) <
      ∫ x, reverseProbe u x ∂gammaMeasure a₂ r₂ := by
  have hr₁ := hr₂.trans hr
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₁ r₁)) :=
    isProbabilityMeasure_gammaMeasure ha₁ hr₁
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₂ r₂)) :=
    isProbabilityMeasure_gammaMeasure ha₂ hr₂
  have hlim : Tendsto (gammaRatio a₁ a₂ r₁ r₂) atTop (𝓝 0) := by
    unfold gammaRatio
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a₁-a₂) (r₁-r₂) (sub_pos.mpr hr)).const_mul
        (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hlim.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num))
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine reverseProbe_separation hB (gamma_density_measurable a₁ r₁)
    (gamma_density_measurable a₂ r₂) (gamma_density_finite _ _) (gamma_density_finite _ _) ?_ ?_
  · intro x hx
    rw [gamma_density_real ha₁ hr₁,gamma_density_real ha₂ hr₂,
      gammaPDFReal_ratio (a₁ := a₁) (r₁ := r₁) ha₂ hr₂ (hB.trans hx)]
    exact mul_le_mul_of_nonneg_right (hb x ((le_max_left _ _).trans hx.le)).le
      (gammaPDFReal_nonneg ha₂ hr₂ _)
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [withDensity_apply _ measurableSet_Ioi]
    apply ne_of_gt
    rw [setLIntegral_pos_iff (gamma_density_measurable _ _)]
    refine (Measure.measure_Ioi_pos volume (B+1)).trans_le (measure_mono ?_)
    intro x hx
    exact ⟨(ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha₂ hr₂
      (lt_trans (by positivity : 0 < B+1) hx))).ne',hx⟩


theorem log_inv_rpow_le {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    s ^ b * max (Real.log (1/s)) 0 ≤ b⁻¹ := by
  have hp := Real.rpow_pos_of_pos hs b
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv,Real.log_rpow hs] at he
  rw [one_div,Real.log_inv]
  have hi : max (-Real.log s) 0 ≤ (s^b)⁻¹ / b := by
    refine max_le ((le_div_iff₀ hb).mpr ?_) (by positivity)
    linarith
  calc
    _ ≤ s ^ b * ((s^b)⁻¹ / b) := mul_le_mul_of_nonneg_left hi hp.le
    _ = b⁻¹ := by field_simp

theorem gamma_log_moment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun s : ℝ => max (Real.log (1/s)) 0) (gammaMeasure a r) := by
  let b := a/2
  have hb : 0 < b := half_pos ha
  let A := gammaNormalizer a r / gammaNormalizer b r
  have hA : 0 < A := div_pos (gammaNormalizer_pos ha hr) (gammaNormalizer_pos hb hr)
  have : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  have hi := (integrable_withDensity_iff_integrable_smul' (gamma_density_measurable b r)
    (gamma_density_finite b r)).mp
    (integrable_const (μ := gammaMeasure b r) (A * b⁻¹))
  rw [gammaMeasure,integrable_withDensity_iff_integrable_smul' (gamma_density_measurable a r)
    (gamma_density_finite a r)]
  have hmeas : Measurable (fun x : ℝ => max (Real.log (1/x)) 0) := by fun_prop
  refine hi.mono' (((gamma_density_measurable a r).ennreal_toReal.mul hmeas).aestronglyMeasurable) ?_
  filter_upwards [volume.ae_ne (0:ℝ)] with s hs
  rcases lt_or_gt_of_ne hs with hn|hp
  · simp [gammaPDF_of_neg hn]
  rw [smul_eq_mul,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (le_max_right _ _)),gamma_density_real ha hr,gamma_density_real hb hr,
    gammaPDFReal_ratio (a₁ := a) (r₁ := r) hb hr hp]
  have hratio : gammaRatio a b r r s = A * s ^ b := by
    simp only [gammaRatio,sub_self,zero_mul,Real.exp_zero,mul_one,
      show a-b=b by unfold b; ring,A]
  rw [hratio]
  have hg := gammaPDFReal_nonneg hb hr s
  linarith only [mul_le_mul_of_nonneg_left (log_inv_rpow_le hp hb) (mul_nonneg hA.le hg)]

theorem nakagami_reverse_band {a₁ a₂ m₁ m₂ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hlt : m₁ < a₁/a₂*m₂) :
    (¬ ∀ u > 0, (∫ x, reverseProbe u x ∂gammaMeasure a₂ (a₂/m₂)) ≤
      ∫ x, reverseProbe u x ∂gammaMeasure a₁ (a₁/m₁)) ∧
    Integrable (fun s : ℝ => max (Real.log (1/s)) 0) (gammaMeasure a₂ (a₂/m₂)) := by
  have hr : a₂/m₂ < a₁/m₁ := by
    rw [div_lt_div_iff₀ hm₂ hm₁,mul_comm a₂]
    rwa [div_mul_eq_mul_div,lt_div_iff₀ ha₂] at hlt
  obtain ⟨u,hu,hw⟩ := ((eventually_gt_atTop 0).and
    (gamma_reverse_laplace (ha₂.trans ha) ha₂ (div_pos ha₂ hm₂) hr)).exists
  exact ⟨fun h => hw.not_ge (h u hu),gamma_log_moment ha₂ (div_pos ha₂ hm₂)⟩


run_cmd do
  for result in #[``reverseProbe_nonneg, ``reverseProbe_integrable, ``reverseProbe_lower, ``reverseProbe_upper, ``reverseProbe_separation, ``gamma_reverse_laplace, ``log_inv_rpow_le, ``gamma_log_moment, ``nakagami_reverse_band] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
