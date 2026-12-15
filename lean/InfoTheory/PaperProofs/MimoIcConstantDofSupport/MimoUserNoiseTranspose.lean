import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossCleanLaw

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

theorem mimoUserNoise_transpose {K M n : ℕ} :
    (Measure.pi (fun _ : Fin K => Measure.pi (fun _ : Fin n => tinNoiseLaw K M))).map
      (fun z (t : Fin n) (i : Fin K) => z i t) =
    Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin K => tinNoiseLaw K M)) := by
  let G := tinNoiseLaw K M
  let I := Σ _ : Fin K, Fin n
  let J := Σ _ : Fin n, Fin K
  let e : J ≃ I := {
    toFun := fun p => ⟨p.2,p.1⟩
    invFun := fun p => ⟨p.2,p.1⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by intro p; cases p; rfl }
  have h1 : (Measure.pi (fun _ : Fin K => Measure.pi (fun _ : Fin n => G))).map
      (fun z (p : I) => z p.1 p.2) = Measure.pi (fun _ : I => G) := by
    have h := Measure.infinitePi_map_piCurry_symm (fun (_ : Fin K) (_ : Fin n) => G)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h2 : (Measure.pi (fun _ : I => G)).map (fun z (p : J) => z (e p)) =
      Measure.pi (fun _ : J => G) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : J => G)
    convert h using 1
    congr 1
  have h3 : (Measure.pi (fun _ : J => G)).map (fun z t i => z ⟨t,i⟩) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin K => G)) := by
    have h := Measure.infinitePi_map_piCurry (fun (_ : Fin n) (_ : Fin K) => G)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  change _ = Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin K => G))
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoUserNoise_transpose).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoUserNoise_transpose depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
