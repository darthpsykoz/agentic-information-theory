import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangularShift

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- The real layer coordinates reassemble into the complex inner product with
the corresponding member of the global frame. -/
theorem layerFrameCoordinate_complex {u : ℕ → ℕ} {L M : ℕ}
    (Ψ : layerFrameIndex u L → Fin M → ℂ) (x : Fin M → ℂ)
    (i : Fin L) (a : Fin (u i.val)) :
    projectionComplexVector (fun q => layerFrameCoordinate Ψ x i q) a =
      ∑ b, star (Ψ ⟨i,a⟩ b) * x b := by
  have hidx (q : Fin 2) : layerQuadratureEquiv u L
      (layerFlatIndexEquiv u L ⟨i, finProdFinEquiv (a,q)⟩) =
      finProdFinEquiv ((Fintype.equivFin (layerFrameIndex u L)) ⟨i,a⟩, q) := by
    change finProdFinEquiv ((Fintype.equivFin (layerFrameIndex u L))
      ⟨i, (finProdFinEquiv.symm (finProdFinEquiv (a,q))).1⟩,
      (finProdFinEquiv.symm (finProdFinEquiv (a,q))).2) = _
    rw [Equiv.symm_apply_apply]
  change (⟨layerFrameCoordinate Ψ x i (finProdFinEquiv (a,0)),
    layerFrameCoordinate Ψ x i (finProdFinEquiv (a,1))⟩ : ℂ) = _
  apply Complex.ext
  all_goals
    simp only [layerFrameCoordinate, hidx, realFrame, projectionRealVector, Equiv.symm_apply_apply]
    simp [projectionRealVector]

/-- A full orthonormal complex frame reconstructs the physical vector from the
real coordinates grouped in unequal-width layers. -/
theorem layerFrame_reconstruct {u : ℕ → ℕ} {L M : ℕ}
    (Ψ : layerFrameIndex u L → Fin M → ℂ)
    (horth : ∀ a b, ∑ c, star (Ψ a c) * Ψ b c = if a = b then (1 : ℂ) else 0)
    (hspan : Submodule.span ℂ (Set.range Ψ) = ⊤) (x : Fin M → ℂ) :
    (∑ i : Fin L, synthesize (fun a => Ψ ⟨i,a⟩)
      (fun q => layerFrameCoordinate Ψ x i q)) = x := by
  have hx : x ∈ Submodule.span ℂ (Set.range Ψ) := by rw [hspan]; trivial
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have hcoord (a : layerFrameIndex u L) : ∑ b, star (Ψ a b) * x b = c a := by
    rw [← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth]
    simp
  ext b
  simp only [Finset.sum_apply, synthesize, layerFrameCoordinate_complex]
  simp_rw [hcoord]
  rw [← Fintype.sum_sigma']
  have hb := congrFun hc b
  simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using hb

open Lean in
run_cmd do
  for decl in #[``layerFrameCoordinate_complex, ``layerFrame_reconstruct] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
