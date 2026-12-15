import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockSmoothingEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast

/-! The latent layer keeps its clean current block and its energy exactly. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory

theorem layerLatentPast_energy_eq {m n : ℕ} (r : ℕ → ℕ)
    (μ : Measure (∀ t : Fin n, layerBlock (n := m) r t)) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (t : Fin n) :
    (∫ z, ∑ u : Fin m, ∑ a : Fin (r t.val), (z.2 u a)^2 ∂layerLatentPast r μ v t) =
      ∫ x, ∑ u : Fin m, ∑ a : Fin (r t.val), (x t u a)^2 ∂μ := by
  let G := Measure.pi (fun i : {i : Fin n // i ≠ t} =>
    Measure.pi (fun _ : Fin m => vectorGaussian (0 : Fin (r i.val.val) → ℝ) v))
  haveI : IsProbabilityMeasure G := by unfold G; infer_instance
  have hg : Measurable (fun z : (∀ i : Fin t.val, Fin m → Fin (r i.val) → ℝ) ×
      layerBlock (n := m) r t => ∑ u : Fin m, ∑ a : Fin (r t.val), (z.2 u a)^2) := by fun_prop
  unfold layerLatentPast
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
  change (∫ z : (∀ i : Fin n, layerBlock (n := m) r i) × _,
    ∑ u : Fin m, ∑ a : Fin (r t.val), (z.1 t u a)^2 ∂(μ.prod G)) = _
  simpa only [probReal_univ, one_smul] using
    (integral_fun_fst (μ := μ) (ν := G) (fun x : ∀ i : Fin n, layerBlock (n := m) r i =>
      ∑ u : Fin m, ∑ a : Fin (r t.val), (x t u a)^2))

open Lean in
run_cmd do
  for decl in #[``layerLatentPast_energy_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
