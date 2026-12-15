import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TreatingInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections

/-! Bounds for the fixed, unscaled antenna laws in Proposition 2. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Set Bornology
open scoped ENNReal

variable {K M N n : ℕ}

theorem compact_signal_image {ι : Type} [Fintype ι]
    (p : ι → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    (hp : ∀ i, IsCompact (p i).support)
    (f : (ι → Fin M → ℂ) → Fin n → ℝ) (hf : Continuous f) :
    IsCompact ((Measure.pi p).map f).support := by
  let s := Set.univ.pi (fun i => (p i).support)
  have hs : IsCompact s := isCompact_univ_pi hp
  have ht : ∀ᵐ x ∂Measure.pi p, x ∈ s := by
    filter_upwards [ae_all_iff.mpr (fun i =>
      (measurePreserving_eval p i).quasiMeasurePreserving.ae (p i).support_mem_ae)] with x hx
    exact fun i _ => hx i
  have hu := hs.image hf
  apply hu.of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed hu.isClosed
  apply (ae_map_iff hf.measurable.aemeasurable hu.measurableSet).mpr
  exact ht.mono fun x hx => Set.mem_image_of_mem f hx

theorem scaled_power_control
    (μ : Fin K → Measure (Fin M → ℂ)) (hμ : ∀ i, IsCompact (μ i).support) :
    ∃ c : ℝ, 0 < c ∧ ∀ P > (0 : ℝ), ∀ i : Fin K,
      ∀ᵐ x ∂(μ i).map (fun x => Real.sqrt (P/c) • x), ∑ a, ‖x a‖ ^ 2 ≤ P := by
  let energy := fun x : Fin M → ℂ => ∑ a, ‖x a‖ ^ 2
  have he : Continuous energy := by unfold energy; fun_prop
  have hc := (isCompact_iUnion hμ).image he
  obtain ⟨C, hC⟩ := hc.bddAbove
  let c := max 1 C
  have hc' : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc', ?_⟩
  intro P hP i
  have hm : Measurable (fun x : Fin M → ℂ => Real.sqrt (P/c) • x) := by fun_prop
  apply (ae_map_iff hm.aemeasurable (measurableSet_le he.measurable measurable_const)).mpr
  filter_upwards [(μ i).support_mem_ae] with x hx
  have hbound : energy x ≤ c :=
    (hC (mem_image_of_mem energy (mem_iUnion.mpr ⟨i,hx⟩))).trans (le_max_right _ _)
  calc
    _ = (P/c) * energy x := by
      simp [energy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg hP.le hc'.le), Finset.mul_sum]
    _ ≤ (P/c) * c := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = P := div_mul_cancel₀ _ hc'.ne'


theorem compact_projection_rate (g : (Fin M → ℂ) → Fin n → ℝ) (hg : Continuous g)
    (μ : Measure (Fin M → ℂ)) (ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (β γ c d : ℝ) (hdim : IsExactDimensional ν β)
    (hγ : γ ≤ liminf (fun s : ℝ => floorQuantizedEntropy s
      ((μ.prod ν).map (fun t => g t.1 + t.2)) / Real.log s) atTop)
    (hc : 0 < c) (hd : 0 ≤ d) (hgap : 2*d < γ - β) :
    ∀ᶠ P : ℝ in atTop, ENNReal.ofReal (d * Real.log P) <
      jointMutualInformation (additiveObservation (Real.sqrt 2 * Real.sqrt (P/c)) g μ ν) := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hν.isBounded
  let f := fun t : (Fin M → ℂ) × (Fin n → ℝ) => g t.1 + t.2
  have hf : Continuous f := (hg.comp continuous_fst).add continuous_snd
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ((hμ.prod hν).image hf).isBounded
  have hj : ∀ᵐ z ∂ν, ∀ i, |z i| ≤ B := by
    filter_upwards [ν.support_mem_ae] with z hz i
    exact (norm_le_pi_norm z i).trans (hB _ hz)
  have hv : ∀ᵐ z ∂μ.prod ν, ∀ i, |(f z) i| ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae μ.support_mem_ae,
      Measure.quasiMeasurePreserving_snd.ae ν.support_mem_ae] with z hz hz' i
    exact (norm_le_pi_norm (f z) i).trans (hC _ (mem_image_of_mem f ⟨hz,hz'⟩))
  have h := projectionRate_of_dimensions g hg.measurable μ ν B C hj hv
    β γ c d hν hdim hγ hc hd hgap
  simpa only [mul_div_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] using h


run_cmd do
  for result in #[``compact_signal_image, ``scaled_power_control, ``compact_projection_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
