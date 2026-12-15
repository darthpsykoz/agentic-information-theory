import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectOperational

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

abbrev mimoCrossPackedCount (K M : ℕ) (j : Fin K) :=
  Fintype.card ({i : Fin K // i ≠ j} × Fin M)

def mimoCrossPackedMap {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K) :
    (Fin (mimoCrossPackedCount K M j) → ℂ) →ₗ[ℝ] (Fin (mimoQuadratureCount N) → ℝ) where
  toFun x := mimoOutputReal (∑ i : {i : Fin K // i ≠ j}, mimoChannelLinear H j i
    (fun b => x ((Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)) (i,b))))
  map_add' x y := by
    change mimoOutputRealLinear _ = mimoOutputRealLinear _ + mimoOutputRealLinear _
    rw [← map_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    change mimoChannelLinear H j i ((fun b => x ((Fintype.equivFin _) (i,b))) +
      (fun b => y ((Fintype.equivFin _) (i,b)))) = _
    rw [map_add]
  map_smul' c x := by
    change mimoOutputRealLinear _ = c • mimoOutputRealLinear _
    rw [← map_smul, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    change ((mimoChannelLinear H j i).restrictScalars ℝ)
      (c • (fun b => x ((Fintype.equivFin _) (i,b)))) = _
    rw [map_smul]
    rfl

/-- One physical input-noise scale works simultaneously for every direct
and packed cross map, with at least half of the covariance reserved. -/
theorem mimo_uniform_direct_cross_half {K M N : ℕ} (H : ConstantMimoChannel K M N) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
        ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoDirectRealMap H j)) *
          (δ • physicalNoiseMatrix (mimoDirectRealMap H j))ᵀ) ∧
      (∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
        ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
          (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) := by
  let d : Fin K ⊕ Fin K → ℕ
    | .inl _ => Fintype.card (Fin M × Bool)
    | .inr j => Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)
  let A : ∀ i, Matrix (Fin (mimoQuadratureCount N)) (Fin (d i)) ℝ
    | .inl j => physicalNoiseMatrix (mimoDirectRealMap H j)
    | .inr j => physicalNoiseMatrix (mimoCrossPackedMap H j)
  obtain ⟨δ,hδ,h⟩ := gaussian_uniform_half_residual_dependent d A
  exact ⟨δ,hδ,fun j => h (.inl j),fun j => h (.inr j)⟩

open Lean in
run_cmd do
  for decl in #[``mimo_uniform_direct_cross_half] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
