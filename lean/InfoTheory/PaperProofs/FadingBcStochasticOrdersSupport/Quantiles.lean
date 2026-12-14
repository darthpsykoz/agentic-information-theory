import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The monotone squared-gain coupling in the degradation construction. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private def cdfCut (μ : Measure ℝ) (u : ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ u ≤ cdf μ s}

private theorem cdfCut_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    (cdfCut μ u).Nonempty := by
  obtain ⟨s, hs⟩ :=
    ((tendsto_cdf_atTop μ).eventually_const_lt hu).and (eventually_ge_atTop 0) |>.exists
  exact ⟨s, hs.2, hs.1.le⟩

private theorem cdfCut_bddBelow (μ : Measure ℝ) (u : ℝ) : BddBelow (cdfCut μ u) :=
  ⟨0, fun _ hs => hs.1⟩

private theorem cdfCut_csInf_mem (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    sInf (cdfCut μ u) ∈ cdfCut μ u := by
  let A := cdfCut μ u
  let q := sInf A
  have hn : A.Nonempty := cdfCut_nonempty μ hu
  have hb : BddBelow A := cdfCut_bddBelow μ u
  have hsub : A ⊆ Ici q := fun _ hx => csInf_le hb hx
  have hq : q ∈ closure A := csInf_mem_closure hn hb
  let _ : NeBot (𝓝[A] q) := mem_closure_iff_nhdsWithin_neBot.mp hq
  exact ⟨le_csInf hn (fun _ hx => hx.1),
    ge_of_tendsto ((cdf μ).right_continuous q |>.mono hsub)
      (eventually_mem_nhdsWithin.mono fun _ hx => hx.2)⟩

/-- The generalized inverse CDF on the unit interval for a nonnegative gain.
The arbitrary value outside the interval does not affect the uniform draw. -/
noncomputable def gainQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then sInf (cdfCut μ u) else 0

private theorem gainQuantile_le_iff {μ : Measure ℝ} {u s : ℝ} (hu : u ∈ Ioo 0 1) :
    gainQuantile μ u ≤ s ↔ 0 ≤ s ∧ u ≤ cdf μ s := by
  simp only [gainQuantile, hu, ite_true]
  constructor
  · intro h
    have hmem := cdfCut_csInf_mem μ hu.2
    exact ⟨hmem.1.trans h, hmem.2.trans (monotone_cdf μ h)⟩
  · exact csInf_le (cdfCut_bddBelow μ u)

private theorem measurable_gainQuantile (μ : Measure ℝ) :
    Measurable (gainQuantile μ) := by
  apply measurable_of_Iic
  intro s
  have he : gainQuantile μ ⁻¹' Iic s =
      (Ioo 0 1 ∩ Iic (cdf μ s) ∩ {u | 0 ≤ s}) ∪
        ((Ioo (0 : ℝ) 1)ᶜ ∩ {u | 0 ≤ s}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simpa only [hu, true_and, not_true_eq_false, false_and, or_false, and_comm]
        using (gainQuantile_le_iff (μ := μ) (s := s) hu)
    · simp only [gainQuantile, hu, ite_false, false_and, not_false_eq_true, true_and, false_or]
  rw [he]
  have hs : MeasurableSet {u : ℝ | 0 ≤ s} := MeasurableSet.const _
  exact ((measurableSet_Ioo.inter measurableSet_Iic).inter hs).union (measurableSet_Ioo.compl.inter hs)

private noncomputable def unitUniform : Measure ℝ := volume.restrict (Ioo 0 1)

private instance : IsProbabilityMeasure unitUniform := by
  refine ⟨?_⟩
  simp [unitUniform, Real.volume_Ioo]

private theorem gainQuantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ s) :
    unitUniform.map (gainQuantile μ) = μ := by
  have hmeas := measurable_gainQuantile μ
  let _ : IsProbabilityMeasure (unitUniform.map (gainQuantile μ)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply hmeas measurableSet_Iic, unitUniform,
    Measure.restrict_apply (hmeas measurableSet_Iic)]
  by_cases hs : 0 ≤ s
  · have he : gainQuantile μ ⁻¹' Iic s ∩ Ioo 0 1 = Ioc 0 (cdf μ s) ∩ Ioo 0 1 := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp [hu, hu.1, hs, gainQuantile_le_iff hu]
      · simp [hu]
    rw [he, ← ofReal_cdf]
    have hAE : Ioc 0 (cdf μ s) ∩ Ioo 0 1 =ᵐ[volume] Ioc 0 (cdf μ s) := by
      filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 1 by simp [ae_iff]] with u hu
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · exact And.left
      · rintro ⟨hu₀, hu₁⟩
        exact ⟨⟨hu₀, hu₁⟩, hu₀, (hu₁.trans (cdf_le_one μ s)).lt_of_ne hu⟩
    rw [measure_congr hAE, Real.volume_Ioc, sub_zero]
  · have he : gainQuantile μ ⁻¹' Iic s ∩ Ioo 0 1 = ∅ := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp [hu, hs, gainQuantile_le_iff hu]
      · simp [hu]
    rw [he, measure_empty]
    exact (measure_mono_null
      (show Iic s ⊆ {s : ℝ | ¬ 0 ≤ s} from fun _ h => fun hn => hs (hn.trans h))
      (ae_iff.mp hnonneg)).symm

/-- The exact quantile-coupling step of Theorem 1(d) → (a). The two
coordinates of the common uniform draw have the prescribed gain laws,
and the first is at least the second almost surely. -/
theorem ordered_gain_quantile_coupling (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (h₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (horder : ∀ t ≥ 0, μ₂ (Ioi t) ≤ μ₁ (Ioi t)) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (gainQuantile μ₁) = μ₁ ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map (gainQuantile μ₂) = μ₂ ∧
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), gainQuantile μ₂ u ≤ gainQuantile μ₁ u) := by
  refine ⟨gainQuantile_map μ₁ h₁, gainQuantile_map μ₂ h₂, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hmem := (gainQuantile_le_iff hu).mp (le_refl (gainQuantile μ₁ u))
  apply (gainQuantile_le_iff hu).mpr
  refine ⟨hmem.1, hmem.2.trans ?_⟩
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  simp only [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  exact tsub_le_tsub_left (horder _ hmem.1) 1

/-- The conditional squared-gain law from the quantile coupling in
Theorem 1(d) → (a). It preserves the second marginal and is supported
on the required interval for almost every first gain. -/
theorem ordered_gain_conditional_kernel (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (h₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (horder : ∀ t ≥ 0, μ₂ (Ioi t) ≤ μ₁ (Ioi t)) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ κ ∘ₘ μ₁ = μ₂ ∧
      ∀ᵐ s ∂μ₁, ∀ᵐ t ∂κ s, 0 ≤ t ∧ t ≤ s := by
  obtain ⟨hmap₁, hmap₂, hle⟩ := ordered_gain_quantile_coupling μ₁ μ₂ h₁ h₂ horder
  have hm₁ := measurable_gainQuantile μ₁
  have hm₂ := measurable_gainQuantile μ₂
  let κ := condDistrib (gainQuantile μ₂) (gainQuantile μ₁) unitUniform
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · rw [← hmap₁, ← hmap₂]
    exact condDistrib_comp_map hm₁.aemeasurable hm₂.aemeasurable
  · apply Measure.ae_ae_of_ae_compProd (p := fun st : ℝ × ℝ => 0 ≤ st.2 ∧ st.2 ≤ st.1)
    rw [← hmap₁, show κ = condDistrib (gainQuantile μ₂) (gainQuantile μ₁)
      (volume.restrict (Ioo (0 : ℝ) 1)) from rfl,
      compProd_map_condDistrib hm₁.aemeasurable hm₂.aemeasurable]
    refine (ae_map_iff (hm₁.prodMk hm₂).aemeasurable
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))).mpr ?_
    have hq₂ := (ae_map_iff hm₂.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))).mp
      (hmap₂.symm ▸ h₂)
    filter_upwards [hq₂, hle] with u hu hleu
    exact ⟨hu, hleu⟩

private noncomputable def squaredGain (h : ℂ) : ℝ := ‖h‖ ^ 2

private theorem measurable_squaredGain : Measurable squaredGain := by
  unfold squaredGain
  fun_prop

/-- The fading-coefficient sampling step of Theorem 1(d) → (a).
Given the first complex fading coefficient, the kernel samples a second
coefficient with the prescribed marginal law and no larger squared gain. -/
theorem ordered_complex_gain_kernel (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (horder : ∀ t ≥ 0, (μ₂.map (fun h => ‖h‖ ^ 2)) (Ioi t) ≤
      (μ₁.map (fun h => ‖h‖ ^ 2)) (Ioi t)) :
    ∃ κ : Kernel ℂ ℂ, IsMarkovKernel κ ∧ κ ∘ₘ μ₁ = μ₂ ∧
      ∀ᵐ h₁ ∂μ₁, ∀ᵐ h₂ ∂κ h₁, ‖h₂‖ ^ 2 ≤ ‖h₁‖ ^ 2 := by
  have hμ (μ : Measure ℂ) : ∀ᵐ s ∂μ.map squaredGain, 0 ≤ s := by
    apply (ae_map_iff measurable_squaredGain.aemeasurable measurableSet_Ici).mpr
    exact Eventually.of_forall fun h => sq_nonneg ‖h‖
  obtain ⟨π, hπ, hmap, hπsupport⟩ :=
    ordered_gain_conditional_kernel (μ₁.map squaredGain) (μ₂.map squaredGain) (hμ _) (hμ _) horder
  let η := condDistrib id squaredGain μ₂
  have hηmarginal : η ∘ₘ (μ₂.map squaredGain) = μ₂ := by
    simpa only [Measure.map_id] using
      (condDistrib_comp_map (μ := μ₂) measurable_squaredGain.aemeasurable measurable_id.aemeasurable)
  have hηsupport : ∀ᵐ s ∂μ₂.map squaredGain, ∀ᵐ h ∂η s, squaredGain h = s := by
    apply Measure.ae_ae_of_ae_compProd (p := fun sh : ℝ × ℂ => squaredGain sh.2 = sh.1)
    rw [compProd_map_condDistrib measurable_squaredGain.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (measurable_squaredGain.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (measurable_squaredGain.comp measurable_snd) measurable_fst)).mpr
        (Eventually.of_forall fun _ => rfl)
  let κ := (η ∘ₖ π).comap squaredGain measurable_squaredGain
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · rw [show κ = (η ∘ₖ π) ∘ₖ Kernel.deterministic squaredGain measurable_squaredGain from
      (Kernel.comp_deterministic_eq_comap _ _).symm,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map measurable_squaredGain,
      ← Measure.comp_assoc, hmap, hηmarginal]
  · rw [← hmap] at hηsupport
    have he : ∀ᵐ s ∂μ₁.map squaredGain, ∀ᵐ t ∂π s, ∀ᵐ h ∂η t, squaredGain h = t :=
      Measure.ae_ae_of_ae_comp hηsupport
    have hg : ∀ᵐ s ∂μ₁.map squaredGain, ∀ᵐ h ∂(η ∘ₖ π) s, squaredGain h ≤ s := by
      filter_upwards [he, hπsupport] with s hs ht
      apply (Kernel.ae_comp_iff
        (measurableSet_le measurable_squaredGain measurable_const)).mpr
      filter_upwards [hs, ht] with t ht' ht''
      exact ht'.mono fun h hh => hh.trans_le ht''.2
    have hset : MeasurableSet {s : ℝ | ∀ᵐ h ∂(η ∘ₖ π) s, squaredGain h ≤ s} := by
      simp only [ae_iff]
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
        ((measurableSet_le (measurable_squaredGain.comp measurable_snd) measurable_fst).compl))
        measurable_const
    have hg' := (ae_map_iff measurable_squaredGain.aemeasurable hset).mp hg
    simpa only [κ, Kernel.comap_apply, squaredGain] using hg'

run_cmd do
  for result in #[``gainQuantile, ``ordered_gain_quantile_coupling,
      ``ordered_gain_conditional_kernel, ``ordered_complex_gain_kernel] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
