import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SubspaceFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LocalDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConfigurationDimensions

/-! Vanishing projected interference in the vertex construction. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Topology
variable {K M N d b : ℕ}

/-- The matrix of a physical cross link as a complex-linear map. -/
def vertexCrossMap (Hc : CrossArray K M N) (j i : Fin K) (h : i ≠ j) :
    (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun x u := ∑ v, Hc ⟨(j,i,u,v), h.symm⟩ * x v
  map_add' x y := by ext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext u; simp [Finset.mul_sum, mul_left_comm]

/-- A point mass has exact dimension zero, also in zero coordinates. -/
theorem exactDimensional_dirac_zero (n : ℕ) :
    IsExactDimensional (Measure.dirac (0 : Fin n → ℝ)) 0 := by
  rw [IsExactDimensional, ae_dirac_eq]
  change Tendsto _ _ _
  have hz : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log (((Measure.dirac (0 : Fin n → ℝ)) (dimensionBall 0 r)).toReal) / Real.log r = 0 := by
    filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r hr
    have hmem : (0 : Fin n → ℝ) ∈ dimensionBall 0 r := by
      simpa [dimensionBall, realCoordinateDistance] using hr
    simp [Measure.dirac_apply, hmem]
  exact tendsto_const_nhds.congr' (hz.mono (fun _ h => h.symm))

/-- For any uniform alignment configuration, synthesis in its transmit
subspaces and analysis in receive-complement frames remove every cross term. -/
theorem vertex_projectedCrossLaw (Hc : CrossArray K M N) (Hd : DirectArray K M N)
    (V : Fin K → Submodule ℂ (Fin M → ℂ)) (W : Fin K → Submodule ℂ (Fin N → ℂ))
    (Ψ : Fin K → Fin d → Fin M → ℂ) (Φ : Fin K → Fin (N-b) → Fin N → ℂ)
    (hΨ : ∀ i k, Ψ i k ∈ V i)
    (hΦ : ∀ j w, w ∈ W j → ∀ k, ∑ u, star (Φ j k u) * w u = 0)
    (hVW : ∀ i j (h : i ≠ j), (V i).map (vertexCrossMap Hc j i h) ≤ W j)
    (η : Fin K → Measure (Fin (d*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)]
    (j : Fin K) :
    projectedCrossLaw ((splitChannel K M N).symm (Hc,Hd)) j (realFrame (Φ j))
      (fun i => (η i).map (synthesize (Ψ i))) = Measure.dirac 0 := by
  let μ : Fin K → Measure (Fin M → ℂ) := fun i => (η i).map (synthesize (Ψ i))
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (continuous_synthesize (Ψ i)).aemeasurable).mpr inferInstance
  have hmem (i : Fin K) : ∀ᵐ x ∂μ i, x ∈ V i := by
    apply (ae_map_iff (continuous_synthesize (Ψ i)).measurable.aemeasurable
      (V i).isClosed_of_finiteDimensional.measurableSet).mpr
    exact Filter.Eventually.of_forall (synthesize_mem (V i) (Ψ i) (hΨ i))
  have hall : ∀ᵐ x ∂(Measure.pi fun i : {i : Fin K // i ≠ j} => μ i.val), ∀ i, x i ∈ V i.val := by
    exact Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hmem i.val))
  unfold projectedCrossLaw
  have hz : projectedCross ((splitChannel K M N).symm (Hc,Hd)) j (realFrame (Φ j)) =ᵐ[
      Measure.pi fun i : {i : Fin K // i ≠ j} => μ i.val] fun _ => 0 := by
    filter_upwards [hall] with x hx
    have hw : (fun u => ∑ i : {i : Fin K // i ≠ j}, ∑ v,
        (splitChannel K M N).symm (Hc,Hd) (j,i.val,u,v) * x i v) ∈ W j := by
      have he : (fun u => ∑ i : {i : Fin K // i ≠ j}, ∑ v,
          (splitChannel K M N).symm (Hc,Hd) (j,i.val,u,v) * x i v) =
          ∑ i : {i : Fin K // i ≠ j}, vertexCrossMap Hc j i.val i.property (x i) := by
        funext u
        simp only [vertexCrossMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro v _
        rw [splitChannel_cross Hc Hd j i.val i.property]
      rw [he]
      exact (W j).sum_mem fun i _ => hVW i.val j i.property
        (Submodule.mem_map_of_mem (hx i))
    let w := fun u => ∑ i : {i : Fin K // i ≠ j}, ∑ v,
      (splitChannel K M N).symm (Hc,Hd) (j,i.val,u,v) * x i v
    change realFrame (Φ j) w = 0
    change projectionRealVector (fun k => ∑ u, star (Φ j k u) * w u) = 0
    have he : (fun k => ∑ u, star (Φ j k u) * w u) = 0 := funext (hΦ j w hw)
    rw [he]
    funext q
    simp [projectionRealVector]
  rw [Measure.map_congr hz, Measure.map_const, measure_univ, one_smul]

open Lean in
run_cmd do
  for decl in #[``vertexCrossMap, ``exactDimensional_dirac_zero, ``vertex_projectedCrossLaw] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
