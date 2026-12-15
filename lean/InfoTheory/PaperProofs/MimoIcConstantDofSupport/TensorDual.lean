import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic

open scoped BigOperators

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- The annihilator for the bilinear (not Hermitian) coordinate pairing. -/
noncomputable def coordinateAnnihilator {m : ℕ} (V : Submodule ℂ (Fin m → ℂ)) :
    Submodule ℂ (Fin m → ℂ) :=
  V.dualAnnihilator.comap (dotProductEquiv ℂ (Fin m)).toLinearMap

@[simp] theorem mem_coordinateAnnihilator_iff {m : ℕ} (V : Submodule ℂ (Fin m → ℂ))
    (u : Fin m → ℂ) : u ∈ coordinateAnnihilator V ↔ ∀ v ∈ V, ∑ i, u i * v i = 0 := by
  simp [coordinateAnnihilator, Submodule.mem_dualAnnihilator, dotProductEquiv, dotProduct]

/-- The annihilator has codimension equal to the dimension of the original subspace. -/
theorem finrank_coordinateAnnihilator {m : ℕ} (V : Submodule ℂ (Fin m → ℂ)) :
    Module.finrank ℂ (coordinateAnnihilator V) = m - Module.finrank ℂ V := by
  let e := dotProductEquiv ℂ (Fin m)
  have hmap : (coordinateAnnihilator V).map e.toLinearMap = V.dualAnnihilator := by
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  have hrank : Module.finrank ℂ (coordinateAnnihilator V) = Module.finrank ℂ V.dualAnnihilator := by
    rw [← hmap, e.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_fin_fun] at h
  rw [hrank]
  omega

/-- A subspace is recovered by taking its bilinear coordinate annihilator twice. -/
theorem coordinateAnnihilator_twice {m : ℕ} (V : Submodule ℂ (Fin m → ℂ)) :
    coordinateAnnihilator (coordinateAnnihilator V) = V := by
  have hle : V ≤ coordinateAnnihilator (coordinateAnnihilator V) := by
    intro v hv
    rw [mem_coordinateAnnihilator_iff]
    intro u hu
    have h := (mem_coordinateAnnihilator_iff V u).mp hu v hv
    simpa only [mul_comm] using h
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_coordinateAnnihilator, finrank_coordinateAnnihilator]
  have hdim : Module.finrank ℂ V ≤ m := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V
  omega

open Lean in
run_cmd do
  for decl in #[``mem_coordinateAnnihilator_iff, ``finrank_coordinateAnnihilator,
      ``coordinateAnnihilator_twice] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
