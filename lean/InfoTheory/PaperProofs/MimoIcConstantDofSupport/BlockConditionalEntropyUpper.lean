import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalScaledEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- The conditional block entropy does not exceed its marginal entropy. -/
theorem conditional_block_le_marginal_entropy {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (P : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure P]
    (g : (Fin n → Fin r → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hμ : P.snd = (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))).withDensity
      (fun x => ENNReal.ofReal (g x)))
    (hmom : ∀ t i, Integrable (fun x => (x t i)^2) P.snd)
    (hfinite : conditionalReferenceKL P (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) P.snd := by
  let e := blockUnflatten n r
  let η := Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))
  let F := P.map (Prod.map id e.symm)
  let μ := P.snd.map e.symm
  let gf := g ∘ e
  have hmap : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : IsProbabilityMeasure F := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hfsnd : F.snd = μ := by
    rw [show F = P.map (Prod.map id e.symm) from rfl, Measure.snd,
      Measure.map_map measurable_snd hmap, show μ = P.snd.map e.symm from rfl,
      Measure.snd, Measure.map_map e.symm.measurable measurable_snd]
    rfl
  have hv : η.map e.symm = (volume : Measure (Fin (n*r) → ℝ)) := by
    rw [show η = (volume : Measure (Fin (n*r) → ℝ)).map e from (blockUnflatten_volume n r).symm,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hμf : μ = volume.withDensity (fun x => ENNReal.ofReal (gf x)) := by
    have hh := map_density_equiv η P.snd g hg hμ e.symm
    rw [hv] at hh
    exact hh
  have hm (u : Fin (n*r)) : Integrable (fun x : Fin (n*r) → ℝ => (x u)^2) μ := by
    apply (integrable_map_measure (g := fun x : Fin (n*r) → ℝ => (x u)^2)
      ((show Measurable (fun x : Fin (n*r) → ℝ => (x u)^2) by fun_prop).aestronglyMeasurable) e.symm.measurable.aemeasurable).mpr
    simpa only [Function.comp_def,e,blockFlatten_apply] using hmom (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have hequiv := conditionalReferenceKL_output_equiv P
    (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) e.symm
  have hQ : (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)).map e.symm =
      vectorGaussian (0 : Fin (n*r) → ℝ) 1 := by
    rw [← blockUnflatten_gaussian (n := n) (r := r) 1,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hk : conditionalReferenceKL F (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤ := by
    rw [← hQ]
    exact hequiv ▸ hfinite
  have hh := conditional_reference_le_marginal_entropy F gf (hg.comp e.measurable) (fun x => hg0 (e x))
    (hfsnd ▸ hμf) (hfsnd ▸ hm) hk
  have hc : Measurable (fun x : Fin (n*r) → ℝ => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 x)) := by
    unfold vectorGaussianPDF; fun_prop
  have hcost : (fun x : Fin (n*r) → ℝ => -Real.log (vectorGaussianPDF (0 : Fin (n*r) → ℝ) 1 x)) ∘ e.symm =
      blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)) := by
    funext x
    exact blockFlatten_gaussian_cost n r x
  have hback := conditionalReferenceEntropy_output_equiv F (vectorGaussian (0 : Fin (n*r) → ℝ) 1) _ hc e
  rw [blockUnflatten_gaussian,hcost] at hback
  have hF : F.map (Prod.map id e) = P := by
    dsimp [F]
    rw [Measure.map_map (measurable_id.prodMap e.measurable) hmap]
    have hid : (Prod.map (id : Γ → Γ) e ∘ Prod.map id e.symm) = id := by
      funext z
      cases z with
      | mk a x => simp
    rw [hid, Measure.map_id]
  rw [hF] at hback
  have hcan := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ)) μ e
  rw [blockUnflatten_volume, show μ = P.snd.map e.symm from rfl,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at hcan
  rw [← hback,hfsnd,← hcan] at hh
  exact hh

open Lean in
run_cmd do
  for decl in #[``conditional_block_le_marginal_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
