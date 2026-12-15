import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProductDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EffectiveProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedRates

/-! Product inputs and interference in full receive coordinates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter MeasureTheory
open scoped Classical

variable {K M N n m : ℕ}

theorem compact_map_signal {E F : Type} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [T2Space F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E}
    {s : Set E} (hs : IsCompact s) (ha : ∀ᵐ x ∂μ, x ∈ s) {f : E → F} (hf : Continuous f) :
    IsCompact (μ.map f).support := by
  have hu := hs.image hf
  apply hu.of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed hu.isClosed
  apply (ae_map_iff hf.measurable.aemeasurable hu.measurableSet).mpr
  exact ha.mono fun x hx => Set.mem_image_of_mem f hx

theorem pair_information_lower
    (η : Measure (Fin (n*2) → ℝ)) (ν : Measure (Fin (m*2) → ℝ))
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (hη : IsCompact η.support) (hν : IsCompact ν.support)
    {a b γ : ℝ} (ha : IsExactDimensional η a) (hb : IsExactDimensional ν b)
    (hg : 0 ≤ γ) (hab : γ ≤ a+b) (hm : γ < 2*(m : ℝ)) :
    ∀ᵐ D : Fin m → Fin n → ℝ × ℝ ∂volume,
      γ ≤ liminf (fun scale : ℝ => floorQuantizedEntropy scale
        (((η.prod ν).map pairSignals).map (mimoRestrictedProjection (v := m) D)) /
        Real.log scale) atTop := by
  let τ := (η.prod ν).map pairSignals
  haveI : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff continuous_pairSignals.measurable.aemeasurable).mpr inferInstance
  have hc : IsCompact τ.support := by
    apply compact_map_signal (hη.prod hν) _ continuous_pairSignals
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae η.support_mem_ae,
      Measure.quasiMeasurePreserving_snd.ae ν.support_mem_ae] with p hp hq
    exact ⟨hp,hq⟩
  apply mimoRestrictedProjection_lowerInformationDimension le_rfl τ hc hm hg
  have he : IsExactDimensional τ (a+b) :=
    exact_dimension_pair η ν pairSignals continuous_pairSignals pairSignals_distance ha hb
  filter_upwards [he] with x hx
  exact hab.trans_eq hx.liminf_eq.symm


open Lean in
run_cmd do
  for decl in #[``compact_map_signal, ``pair_information_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
