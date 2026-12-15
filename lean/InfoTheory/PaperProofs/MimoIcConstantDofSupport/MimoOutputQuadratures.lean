import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoObservationProduct

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal BigOperators

abbrev mimoQuadratureCount (N : ℕ) := Fintype.card (Fin N × Bool)

def mimoOutputReal {N : ℕ} (x : Fin N → ℂ) : Fin (mimoQuadratureCount N) → ℝ :=
  fun q => let p := (Fintype.equivFin (Fin N × Bool)).symm q
    if p.2 then (x p.1).im else (x p.1).re

def mimoOutputComplex {N : ℕ} (x : Fin (mimoQuadratureCount N) → ℝ) : Fin N → ℂ :=
  fun b => (x ((Fintype.equivFin (Fin N × Bool)) (b,false)) : ℂ) +
    (x ((Fintype.equivFin (Fin N × Bool)) (b,true)) : ℂ)*Complex.I

@[simp] theorem mimoOutputComplex_real {N : ℕ} (x : Fin N → ℂ) :
    mimoOutputComplex (mimoOutputReal x) = x := by
  ext b <;> simp [mimoOutputComplex, mimoOutputReal]

def mimoOutputRealLinear {N : ℕ} : (Fin N → ℂ) →ₗ[ℝ] (Fin (mimoQuadratureCount N) → ℝ) where
  toFun := mimoOutputReal
  map_add' x y := by ext q; simp [mimoOutputReal]; split_ifs <;> simp
  map_smul' c x := by ext q; simp [mimoOutputReal]

def mimoReceiverQuadratures {K N : ℕ} (j : Fin K) (z : TinNoiseIndex K N → ℝ) :
    Fin (mimoQuadratureCount N) → ℝ := fun q =>
  let p := (Fintype.equivFin (Fin N × Bool)).symm q
  z (j,p.1,p.2)

theorem mimoReceiverQuadratures_law {K N : ℕ} (j : Fin K) :
    (tinNoiseLaw K N).map (mimoReceiverQuadratures j) =
      Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)) := by
  let e := Fintype.equivFin (Fin N × Bool)
  let f : (TinNoiseIndex K N → ℝ) → (Fin N × Bool → ℝ) := fun z u => z (j,u.1,u.2)
  let g : (Fin N × Bool → ℝ) → (Fin (mimoQuadratureCount N) → ℝ) := fun x q => x (e.symm q)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (tinNoiseLaw K N).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, show (tinNoiseLaw K N).map f = _ from tinNoiseLaw_receiver j]
  have h := Measure.pi_map_piCongrLeft e (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))
  convert h using 1
  congr 1
  funext x q
  simp [g,e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

theorem mimoReceiverQuadratures_block_law {K N n : ℕ} (j : Fin K) :
    (Measure.pi (fun _ : Fin n => tinNoiseLaw K N)).map (fun z t => mimoReceiverQuadratures j (z t)) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))) := by
  have hf : Measurable (mimoReceiverQuadratures (N := N) j) := by unfold mimoReceiverQuadratures; fun_prop
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  congr 1
  funext t
  exact mimoReceiverQuadratures_law j

@[simp] theorem mimoOutputComplex_noise {K N : ℕ} (j : Fin K) (z : TinNoiseIndex K N → ℝ) :
    mimoOutputComplex (mimoReceiverQuadratures j z) =
      fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I := by
  ext b
  simp [mimoOutputComplex, mimoReceiverQuadratures]

open Lean in
run_cmd do
  for decl in #[``mimoOutputComplex_real, ``mimoReceiverQuadratures_law,
      ``mimoReceiverQuadratures_block_law, ``mimoOutputComplex_noise] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
