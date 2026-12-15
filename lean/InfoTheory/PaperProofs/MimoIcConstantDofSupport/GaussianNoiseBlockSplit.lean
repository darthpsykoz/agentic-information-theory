import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseSmallScale
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- The same small input-noise scale and complementary Gaussian matrix work
independently at every time, for every finite block length. -/
theorem gaussian_noise_split_all_blocks {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∃ (δ : ℝ) (B : Matrix (Fin m) (Fin m) ℝ), 0 < δ ∧ ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n =>
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map
        (fun z t i => (∑ x, (z t).1 x * (δ * A i x)) + ∑ y, (z t).2 y * B i y) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1)) := by
  obtain ⟨δ,hδ,hpsd⟩ := gaussian_small_scale_psd A
  obtain ⟨B,hB⟩ := gaussian_noise_split_of_psd (δ • A) hpsd
  refine ⟨δ,B,hδ,?_⟩
  intro n
  have hf : Measurable (fun z : (Fin d → ℝ) × (Fin m → ℝ) => fun i =>
      (∑ x, z.1 x * (δ * A i x)) + ∑ y, z.2 y * B i y) := by fun_prop
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  congr 1
  funext t
  simpa only [Matrix.smul_apply, smul_eq_mul] using hB

/-- Adding an arbitrary independent signal to both sides of a Gaussian noise
split preserves the entire signal/output joint law. -/
theorem gaussian_noise_split_joint {X : Type*} [MeasurableSpace X] {m d n : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (δ : ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hsplit : (Measure.pi (fun _ : Fin n =>
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map
        (fun z t i => (∑ x, (z t).1 x * (δ * A i x)) + ∑ y, (z t).2 y * B i y) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1)))
    (P : Measure X) [IsProbabilityMeasure P] (g : X → Fin n → Fin m → ℝ) (hg : Measurable g) :
    (P.prod (Measure.pi (fun _ : Fin n =>
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin m => gaussianReal 0 1))))).map
      (fun z => (z.1, g z.1 + fun t i => (∑ x, (z.2 t).1 x * (δ * A i x)) +
        ∑ y, (z.2 t).2 y * B i y)) =
    (P.prod (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map
      (fun z => (z.1, g z.1 + z.2)) := by
  let f : (Fin n → (Fin d → ℝ) × (Fin m → ℝ)) → Fin n → Fin m → ℝ :=
    fun z t i => (∑ x, (z t).1 x * (δ * A i x)) + ∑ y, (z t).2 y * B i y
  have hf : Measurable f := by unfold f; fun_prop
  have ho : Measurable (fun z : X × (Fin n → Fin m → ℝ) => (z.1,g z.1+z.2)) := by fun_prop
  have hprod : P.prod ((Measure.pi (fun _ : Fin n =>
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map f) =
      (P.prod (Measure.pi (fun _ : Fin n =>
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin m => gaussianReal 0 1))))).map (Prod.map id f) := by
    simpa only [Measure.map_id] using Measure.map_prod_map P _ measurable_id hf
  rw [← hsplit]
  change _ = (P.prod ((Measure.pi (fun _ : Fin n =>
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map f)).map _
  rw [hprod, Measure.map_map ho (measurable_id.prodMap hf)]
  rfl

open Lean in
run_cmd do
  for decl in #[``gaussian_noise_split_all_blocks, ``gaussian_noise_split_joint] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
