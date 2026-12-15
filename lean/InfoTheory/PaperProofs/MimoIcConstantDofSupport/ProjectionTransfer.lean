import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionEnergy

/-! Transfer of finite energy by an averaged inverse-power estimate. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory
open scoped ENNReal Topology

theorem inverseDistancePower_measurable {n : ℕ} (q : ℝ) :
    Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => inverseDistancePower q xy.1 xy.2) := by
  have h : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => realCoordinateDistance xy.1 xy.2) := by
    unfold realCoordinateDistance
    fun_prop
  exact (ENNReal.continuous_rpow_const.measurable.comp h.ennreal_ofReal).inv

private theorem projectionEnergy_map {n m : ℕ} (q : ℝ) (μ : Measure (Fin n → ℝ)) [SFinite μ]
    {g : (Fin n → ℝ) → (Fin m → ℝ)} (hg : Measurable g) :
    projectionEnergy q (μ.map g) =
      ∫⁻ xy, inverseDistancePower q (g xy.1) (g xy.2) ∂(μ.prod μ) := by
  unfold projectionEnergy
  rw [Measure.map_prod_map μ μ hg hg]
  exact lintegral_map (inverseDistancePower_measurable q) (hg.prodMap hg)

private theorem ae_inner_integral_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Measure α) [SFinite κ] (P : Measure β) [SFinite P]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) {F : β → ℝ≥0∞}
    (hF : ∫⁻ y, F y ∂P ≠ ∞) (h : ∀ y, (∫⁻ a, f (a,y) ∂κ) ≤ F y) :
    ∀ᵐ a ∂κ, (∫⁻ y, f (a,y) ∂P) ≠ ∞ := by
  let I := fun a : α => ∫⁻ y, f (a,y) ∂P
  have hI : Measurable I := Measurable.lintegral_prod_right' (ν := P) hf
  have hf' : Measurable (fun p : β × α => f p.swap) := hf.comp measurable_swap
  have hfin : (∫⁻ a, I a ∂κ) ≠ ∞ := by
    change (∫⁻ a, ∫⁻ y, f (a,y) ∂P ∂κ) ≠ ∞
    rw [← lintegral_prod (μ := κ) (ν := P) f hf.aemeasurable,
      ← lintegral_prod_swap (μ := κ) (ν := P) f,
      lintegral_prod (μ := P) (ν := κ) _ hf'.aemeasurable]
    exact ne_top_of_le_ne_top hF (lintegral_mono h)
  exact (ae_lt_top hI hfin).mono (fun _ ha => ha.ne)

/-- Tonelli transfers finite energy to almost every parameter whenever the
averaged kernel obeys the manuscript's inverse-power comparison. -/
theorem projectionEnergy_map_ae_ne_top {α : Type*} [MeasurableSpace α] {n m : ℕ}
    (κ : Measure α) [SFinite κ] (μ : Measure (Fin n → ℝ)) [SFinite μ]
    (g : α → (Fin n → ℝ) → (Fin m → ℝ))
    (hg : Measurable (fun p : α × (Fin n → ℝ) => g p.1 p.2))
    {q : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : projectionEnergy q μ ≠ ∞)
    (hkernel : ∀ x y : Fin n → ℝ,
      (∫⁻ a, inverseDistancePower q (g a x) (g a y) ∂κ) ≤ C * inverseDistancePower q x y) :
    ∀ᵐ a ∂κ, projectionEnergy q (μ.map (g a)) ≠ ∞ := by
  let f := fun p : α × ((Fin n → ℝ) × (Fin n → ℝ)) =>
    inverseDistancePower q (g p.1 p.2.1) (g p.1 p.2.2)
  have hgl : Measurable (fun p : α × ((Fin n → ℝ) × (Fin n → ℝ)) => g p.1 p.2.1) :=
    hg.comp (show Measurable (fun p : α × ((Fin n → ℝ) × (Fin n → ℝ)) => (p.1,p.2.1)) from by fun_prop)
  have hgr : Measurable (fun p : α × ((Fin n → ℝ) × (Fin n → ℝ)) => g p.1 p.2.2) :=
    hg.comp (show Measurable (fun p : α × ((Fin n → ℝ) × (Fin n → ℝ)) => (p.1,p.2.2)) from by fun_prop)
  let G : α × ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun p => (g p.1 p.2.1,g p.1 p.2.2)
  have hG : Measurable G := hgl.prodMk hgr
  have hf : Measurable f := by
    change Measurable ((fun xy : (Fin m → ℝ) × (Fin m → ℝ) => inverseDistancePower q xy.1 xy.2) ∘ G)
    exact (inverseDistancePower_measurable (n := m) q).comp hG
  have hCμ : (∫⁻ xy : (Fin n → ℝ) × (Fin n → ℝ),
      C * inverseDistancePower q xy.1 xy.2 ∂(μ.prod μ)) ≠ ∞ := by
    have hmeas : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => inverseDistancePower q xy.1 xy.2) :=
      inverseDistancePower_measurable q
    rw [lintegral_const_mul C hmeas]
    exact ENNReal.mul_ne_top hC hμ
  have hloc : ∀ᵐ a ∂κ, (∫⁻ xy, f (a,xy) ∂(μ.prod μ)) ≠ ∞ :=
    ae_inner_integral_finite κ (μ.prod μ) hf hCμ (fun xy => hkernel xy.1 xy.2)
  refine hloc.mono ?_
  intro a ha
  have hgA : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
  rw [projectionEnergy_map q μ hgA]
  exact ha

private theorem normalized_restrict_probability {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (A : Set (Fin n → ℝ)) (hA : μ A ≠ 0) :
    IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := by
  rw [isProbabilityMeasure_iff,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hA (measure_ne_top μ A)

private theorem normalized_restrict_mul {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (A : Set (Fin n → ℝ)) (hA : μ A ≠ 0) :
    μ A • ((μ A)⁻¹ • μ.restrict A) = μ.restrict A := by
  rw [smul_smul,ENNReal.mul_inv_cancel hA (measure_ne_top μ A),one_smul]

private theorem projectionEnergy_normalized_restrict_ne_top {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (A : Set (Fin n → ℝ)) (hA : μ A ≠ 0) {q : ℝ}
    (hfin : projectionEnergy q (μ.restrict A) ≠ ∞) :
    projectionEnergy q ((μ A)⁻¹ • μ.restrict A) ≠ ∞ := by
  unfold projectionEnergy at *
  rw [Measure.prod_smul_left, Measure.prod_smul_right,lintegral_smul_measure,lintegral_smul_measure]
  have hm : (μ A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hA
  exact ENNReal.mul_ne_top hm (ENNReal.mul_ne_top hm hfin)

private theorem normalized_restrict_mixture {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) :
    ∃ ρ : Measure (Fin n → ℝ), IsProbabilityMeasure ρ ∧
      μ = μ A • ((μ A)⁻¹ • μ.restrict A) + (1-μ A) • ρ := by
  rw [normalized_restrict_mul μ A hA₀]
  by_cases h : μ Aᶜ = 0
  · refine ⟨μ,inferInstance,?_⟩
    have h1 : μ A = 1 := (prob_compl_eq_zero_iff hA).mp h
    have h2 : μ.restrict Aᶜ = 0 := Measure.restrict_eq_zero.mpr h
    simpa only [h1,tsub_self,zero_smul,add_zero,h2] using (Measure.restrict_add_restrict_compl hA (μ := μ)).symm
  · refine ⟨(μ Aᶜ)⁻¹ • μ.restrict Aᶜ,normalized_restrict_probability μ Aᶜ h,?_⟩
    rw [← prob_compl_eq_one_sub hA,normalized_restrict_mul μ Aᶜ h]
    exact (Measure.restrict_add_restrict_compl hA).symm

/-- For fixed `q < γ` and a permitted mass loss, local dimension and the
averaged kernel comparison give the lower information-dimension estimate. -/
theorem lowerLocalDimension_projection_q {α : Type*} [MeasurableSpace α] {n m : ℕ} (hm : 0 < m)
    (κ : Measure α) [SFinite κ] (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (g : α → (Fin n → ℝ) → (Fin m → ℝ))
    (hg : Measurable (fun p : α × (Fin n → ℝ) => g p.1 p.2))
    (hbox : ∀ a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂μ, ∀ i, |g a x i| ≤ R)
    {γ q η : ℝ} (hq : 0 < q) (hqγ : q < γ) (hη : 0 < η) (hη₁ : η < 1)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hγ : ∀ᵐ x ∂μ, γ ≤ lowerLocalDimension μ x)
    (hkernel : ∀ x y : Fin n → ℝ,
      (∫⁻ a, inverseDistancePower q (g a x) (g a y) ∂κ) ≤ C * inverseDistancePower q x y) :
    ∀ᵐ a ∂κ, (1-η)*q ≤ liminf (fun s : ℝ => floorQuantizedEntropy s (μ.map (g a)) / Real.log s) atTop := by
  obtain ⟨b,hqb,hbγ⟩ := exists_between hqγ
  obtain ⟨A,r,hA,hr,hAmass,hM⟩ := lowerLocalDimension_large_upper_power_set (hq.trans hqb) hbγ hη hγ
  let t := (μ A).toReal
  have ht : 0 < t := (sub_pos.mpr hη₁).trans hAmass
  have ht₁ : t ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hA₀ : μ A ≠ 0 := by intro h; simp [t,h] at ht
  let ν := (μ A)⁻¹ • μ.restrict A
  haveI : IsProbabilityMeasure ν := normalized_restrict_probability μ A hA₀
  have henergy : projectionEnergy q ν ≠ ∞ := projectionEnergy_normalized_restrict_ne_top μ A hA₀
    (projectionEnergy_restrict_ne_top μ A hA hr hq hqb hM)
  obtain ⟨ρ,hρ,hμ⟩ := normalized_restrict_mixture μ A hA hA₀
  letI : IsProbabilityMeasure ρ := hρ
  have htE : ENNReal.ofReal t = μ A := ENNReal.ofReal_toReal (measure_ne_top μ _)
  have ht' : ENNReal.ofReal (1-t) = 1-μ A := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_one,htE]
  filter_upwards [projectionEnergy_map_ae_ne_top κ ν g hg hC henergy hkernel] with a hfin
  obtain ⟨R,hR,hμR⟩ := hbox a
  have hgA : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure (μ.map (g a)) := (Measure.isProbabilityMeasure_map_iff hgA.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ν.map (g a)) := (Measure.isProbabilityMeasure_map_iff hgA.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ρ.map (g a)) := (Measure.isProbabilityMeasure_map_iff hgA.aemeasurable).mpr inferInstance
  have hRm : MeasurableSet {y : Fin m → ℝ | ∀ i, |y i| ≤ R} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
  have hmbox := (ae_map_iff hgA.aemeasurable hRm).mpr hμR
  have hnbox := (ae_map_iff hgA.aemeasurable hRm).mpr
    (Measure.ae_smul_measure (ae_restrict_of_ae (s := A) hμR) (μ A)⁻¹)
  have hmix : μ.map (g a) = ENNReal.ofReal t • ν.map (g a) + ENNReal.ofReal (1-t) • ρ.map (g a) := by
    rw [htE,ht']
    have h := congrArg (Measure.map (g a)) hμ
    change μ.map (g a) = (μ A • ν + (1-μ A) • ρ).map (g a) at h
    simpa only [Measure.map_add _ _ hgA,Measure.map_smul _ hgA.aemeasurable] using h
  have hkey := floorQuantizedEntropy_liminf_ge_mixture_energy hm (μ.map (g a))
    (ν.map (g a)) (ρ.map (g a)) hR ht.le ht₁ hq hmix hmbox hnbox hfin
  exact (mul_le_mul_of_nonneg_right hAmass.le hq.le).trans hkey

/-- The full lower-dimension conclusion follows from the family of
averaged kernel estimates at exponents below the original local dimension. -/
theorem lowerLocalDimension_projection_of_kernel {α : Type*} [MeasurableSpace α]
    {n m : ℕ} (hm : 0 < m) (κ : Measure α) [SFinite κ]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (g : α → (Fin n → ℝ) → (Fin m → ℝ))
    (hg : Measurable (fun p : α × (Fin n → ℝ) => g p.1 p.2))
    (hbox : ∀ a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂μ, ∀ i, |g a x i| ≤ R)
    {γ : ℝ} (hγ : ∀ᵐ x ∂μ, γ ≤ lowerLocalDimension μ x)
    (hkernel : ∀ q > 0, q < γ → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x y : Fin n → ℝ,
      (∫⁻ a, inverseDistancePower q (g a x) (g a y) ∂κ) ≤ C * inverseDistancePower q x y) :
    ∀ᵐ a ∂κ, γ ≤ liminf (fun s : ℝ => floorQuantizedEntropy s (μ.map (g a)) / Real.log s) atTop := by
  let d := fun a : α => liminf (fun s : ℝ => floorQuantizedEntropy s (μ.map (g a)) / Real.log s) atTop
  have hcover : ∀ᵐ a ∂κ, ∀ q η : ℚ, (0 < (q : ℝ) ∧ (q : ℝ) < γ ∧ 0 < (η : ℝ) ∧ (η : ℝ) < 1) →
      (1-(η : ℝ))*(q : ℝ) ≤ d a := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun η => ?_))
    by_cases h : 0 < (q : ℝ) ∧ (q : ℝ) < γ ∧ 0 < (η : ℝ) ∧ (η : ℝ) < 1
    · obtain ⟨C,hC,hCker⟩ := hkernel _ h.1 h.2.1
      exact (lowerLocalDimension_projection_q hm κ μ g hg hbox h.1 h.2.1 h.2.2.1 h.2.2.2 hC hγ hCker).mono
        (fun _ ha _ => ha)
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  filter_upwards [hcover] with a ha
  change γ ≤ d a
  by_contra! haγ
  obtain ⟨R,hR,hboxR⟩ := hbox a
  have hgA : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure (μ.map (g a)) := (Measure.isProbabilityMeasure_map_iff hgA.aemeasurable).mpr inferInstance
  have hRm : MeasurableSet {y : Fin m → ℝ | ∀ i, |y i| ≤ R} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
  have hmbox := (ae_map_iff hgA.aemeasurable hRm).mpr hboxR
  have hbd := floorQuantizedEntropy_normalized_isBoundedUnder_le (μ.map (g a)) hR hmbox
  have hd₀ : 0 ≤ d a := by
    apply le_liminf_of_le hbd.isCoboundedUnder_ge
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact div_nonneg (floorQuantizedEntropy_nonneg (μ.map (g a)) s) (Real.log_nonneg (by linarith))
  obtain ⟨q,hqd,hqγ⟩ := exists_rat_btwn haγ
  have hq : 0 < (q : ℝ) := hd₀.trans_lt hqd
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (((q : ℝ)-d a)/(q : ℝ)) from
    lt_min zero_lt_one (div_pos (sub_pos.mpr hqd) hq))
  have hη₁ := hη'.trans_le (min_le_left _ _)
  have hη₂ := (lt_div_iff₀ hq).mp (hη'.trans_le (min_le_right _ _))
  have hd := ha q η ⟨hq,hqγ,hη,hη₁⟩
  linarith only [hd,hη₂]

open Lean in
run_cmd do
  for decl in #[``inverseDistancePower_measurable, ``projectionEnergy_map_ae_ne_top,
      ``lowerLocalDimension_projection_q, ``lowerLocalDimension_projection_of_kernel] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
