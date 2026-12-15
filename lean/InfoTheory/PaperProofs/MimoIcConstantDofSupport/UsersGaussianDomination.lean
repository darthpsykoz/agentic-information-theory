import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianFlat
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingScale

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- A surjective output of independent positive-variance user Gaussians has
bounded Lebesgue density. -/
theorem usersGaussian_map_le_volume {k r s : ℕ} (v : ℝ≥0) (hv : v ≠ 0)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (hL : Function.Surjective L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (Measure.pi (fun _ : Fin k => vectorGaussian (0 : Fin r → ℝ) v)).map L ≤ C • volume := by
  let σ := Real.sqrt (v : ℝ)
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ : σ ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
  have hvar : noiseVariance σ = v := by
    ext
    simp [noiseVariance, σ, Real.sq_sqrt hvpos.le]
  let P : (Fin (k*r) → ℝ) →ₗ[ℝ] (Fin k → Fin r → ℝ) :=
    { toFun := fun x i j => x (finProdFinEquiv (i,j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let S : (Fin (k*r) → ℝ) →ₗ[ℝ] (Fin (k*r) → ℝ) :=
    { toFun := fun x => σ • x
      map_add' := by intros; simp [smul_add]
      map_smul' := by intros; ext; simp [smul_eq_mul]; ring }
  have hP : Function.Surjective P := by
    intro y
    refine ⟨fun u => y (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2, ?_⟩
    ext i j
    change y (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = y i j
    rw [Equiv.symm_apply_apply]
  have hS : Function.Surjective S := by
    intro y
    refine ⟨σ⁻¹ • y, ?_⟩
    ext i
    simp [S, smul_eq_mul, hσ]
  have ht : Function.Surjective (L.comp (P.comp S)) := hL.comp (hP.comp hS)
  obtain ⟨C,hC,hbound⟩ := surjective_linear_gaussian_le_volume (L.comp (P.comp S)) ht
  refine ⟨C,hC,?_⟩
  rw [nested_vectorGaussian_eq_flat v, ← hvar, ← vectorGaussian_scale σ,
    Measure.map_map L.continuous_of_finiteDimensional.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact hbound

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``usersGaussian_map_le_volume).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "usersGaussian_map_le_volume depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
