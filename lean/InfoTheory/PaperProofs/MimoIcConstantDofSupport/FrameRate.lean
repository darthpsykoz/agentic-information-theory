import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical

variable {K M N n m : ℕ}

/-- The antenna input laws obtained by synthesizing independent coefficient laws. -/
def frameInputs (Ψ : Fin K → Fin n → Fin M → ℂ)
    (η : Fin K → Measure (Fin (n*2) → ℝ)) (i : Fin K) : Measure (Fin M → ℂ) :=
  (η i).map (synthesize (Ψ i))

instance frameInputs_prob (Ψ : Fin K → Fin n → Fin M → ℂ)
    (η : Fin K → Measure (Fin (n*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)] (i : Fin K) :
    IsProbabilityMeasure (frameInputs Ψ η i) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_synthesize (Ψ i)).measurable.aemeasurable).mpr inferInstance

/-- The projected interference depends only on cross links. -/
def frameInterference (Hc : CrossArray K M N) (j : Fin K) (Φ : Fin m → Fin N → ℂ)
    (Ψ : Fin K → Fin n → Fin M → ℂ) (η : Fin K → Measure (Fin (n*2) → ℝ)) :
    Measure (Fin (m*2) → ℝ) :=
  projectedCrossLaw ((splitChannel K M N).symm (Hc,0)) j (realFrame Φ) (frameInputs Ψ η)

instance frameInterference_prob (Hc : CrossArray K M N) (j : Fin K)
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin n → Fin M → ℂ)
    (η : Fin K → Measure (Fin (n*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)] :
    IsProbabilityMeasure (frameInterference Hc j Φ Ψ η) := by
  unfold frameInterference
  infer_instance

/-- The physical total signal is the restricted projection of the paired
coefficient and interference law. -/
theorem frame_total_law (Hc : CrossArray K M N) (Hd : DirectArray K M N) (j : Fin K)
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin n → Fin M → ℂ)
    (η : Fin K → Measure (Fin (n*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)] :
    projectedTotalLaw ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ) (frameInputs Ψ η) =
      (((η j).prod (frameInterference Hc j Φ Ψ η)).map pairSignals).map
        (mimoRestrictedProjection (v := m) (effectiveDirect j Φ (Ψ j) Hd)) := by
  let ν := frameInterference Hc j Φ Ψ η
  haveI : IsProbabilityMeasure ν := by
    dsimp [ν, frameInterference]
    infer_instance
  have hc : projectedCrossLaw ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ) (frameInputs Ψ η) = ν :=
    projectedCrossLaw_split Hc Hd j (realFrame Φ) (frameInputs Ψ η)
  have hs : Measurable (synthesize (Ψ j)) := (continuous_synthesize _).measurable
  have hp : Measurable (pairSignals (n := n) (m := m)) := continuous_pairSignals.measurable
  have hm : Measurable (mimoRestrictedProjection (v := m) (effectiveDirect j Φ (Ψ j) Hd)) :=
    (mimoRestrictedProjection_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  unfold projectedTotalLaw
  rw [hc]
  change (((η j).map (synthesize (Ψ j))).prod ν).map _ = _
  have hprod : (((η j).map (synthesize (Ψ j))).prod ν) =
      ((η j).prod ν).map (Prod.map (synthesize (Ψ j)) id) := by
    simpa using Measure.map_prod_map (η j) ν hs measurable_id
  rw [hprod]
  rw [Measure.map_map (by fun_prop) (hs.prodMap measurable_id), Measure.map_map hm hp]
  apply Measure.map_congr
  apply Filter.Eventually.of_forall
  rintro ⟨x,z⟩
  change projectedDirect ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ) (synthesize (Ψ j) x) + z = _
  rw [projectedDirect_synthesize]
  change _ = mimoRestrictedProjection (v := m) (effectiveDirect j Φ (Ψ j) Hd) (pairSignals (x,z))
  rw [mimoRestrictedProjection_pairSignals]

/-- Generic direct links achieve every rate below the stated dimensional gap. -/
theorem ae_frame_rate (Hc : CrossArray K M N)
    (Φ : Fin K → Fin m → Fin N → ℂ) (Ψ : Fin K → Fin n → Fin M → ℂ)
    (η : Fin K → Measure (Fin (n*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)]
    (a β γ : Fin K → ℝ) (hη : ∀ i, IsCompact (η i).support)
    (ha : ∀ i, IsExactDimensional (η i) (a i))
    (hΦ : ∀ j i k, ∑ u, star (Φ j i u) * Φ j k u = if i = k then (1 : ℂ) else 0)
    (hΨ : ∀ j i k, ∑ v, star (Ψ j i v) * Ψ j k v = if i = k then (1 : ℂ) else 0)
    (hβ : ∀ j, IsExactDimensional (frameInterference Hc j (Φ j) Ψ η) (β j))
    (hγ₀ : ∀ j, 0 ≤ γ j) (hγ : ∀ j, γ j ≤ a j + β j)
    (hγm : ∀ j, γ j < 2*(m : ℝ))
    (d : ℝ) (hd : 0 ≤ d) (hgap : ∀ j, 2*d < γ j - β j) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, ∀ᶠ P : ℝ in atTop,
      symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P d := by
  have hinput (i : Fin K) : IsCompact (frameInputs Ψ η i).support := by
    exact compact_map_signal (hη i) (η i).support_mem_ae (continuous_synthesize (Ψ i))
  have hinter (j : Fin K) : IsCompact (frameInterference Hc j (Φ j) Ψ η).support := by
    unfold frameInterference projectedCrossLaw
    apply compact_signal_image (fun i : {i : Fin K // i ≠ j} => frameInputs Ψ η i.val)
      (fun i => hinput i.val) _
    unfold projectedCross
    apply (realFrame (Φ j)).continuous_of_finiteDimensional.comp
    fun_prop
  have hgeneric (j : Fin K) : ∀ᵐ Hd : DirectArray K M N ∂volume,
      γ j ≤ liminf (fun s : ℝ => floorQuantizedEntropy s
        (projectedTotalLaw ((splitChannel K M N).symm (Hc,Hd)) j (realFrame (Φ j)) (frameInputs Ψ η)) /
          Real.log s) atTop := by
    have he := pair_information_lower (η j) (frameInterference Hc j (Φ j) Ψ η)
      (hη j) (hinter j) (ha j) (hβ j) (hγ₀ j) (hγ j) (hγm j)
    have hdirect := ae_effectiveDirect j (Φ j) (Ψ j) (hΦ j) (hΨ j) he
    filter_upwards [hdirect] with Hd hD
    rwa [frame_total_law]
  filter_upwards [ae_all_iff.mpr hgeneric] with Hd hD
  apply projected_dimension_rate ((splitChannel K M N).symm (Hc,Hd))
    (fun j => realFrame (Φ j)) (frameInputs Ψ η) hinput ?_ d hd β γ ?_ hD hgap
  · intro j
    apply tinNoiseLaw_map_orthonormal_rows j (realFrame (Φ j))
    simpa [complexCoordinateUnit] using realFrame_orthonormal (Φ j) (hΦ j)
  · intro j
    rw [projectedCrossLaw_split]
    exact hβ j

open Lean in
run_cmd do
  for decl in #[``frameInputs_prob, ``frameInterference_prob, ``frame_total_law, ``ae_frame_rate] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
