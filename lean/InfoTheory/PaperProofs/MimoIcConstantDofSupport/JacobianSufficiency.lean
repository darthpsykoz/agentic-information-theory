import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ImplicitRange
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockGraphs
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TupleClosed
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianCertificate

/-! Sufficiency of the Jacobian criterion. At the block diagonal channel
the graph equation is exactly linear in the two graph maps. A surjective
Jacobian therefore gives an open neighborhood of feasible channels. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Configuration Matrix
open scoped Topology Classical
set_option synthInstance.maxSize 256

variable {K M N x y : ℕ}

private def blockChannel
    (em : (Fin x ⊕ Fin (M-x)) ≃ Fin M) (en : (Fin y ⊕ Fin (N-y)) ≃ Fin N)
    (U : LinkIndex K → Matrix (Fin y) (Fin x) ℂ)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) ℂ) :
    CrossArray K M N := fun a =>
  let l : LinkIndex K := ⟨a.val.1, a.val.2.1, Ne.symm a.property⟩
  Matrix.fromBlocks (U l) 0 0 (D l) (en.symm a.val.2.2.1) (em.symm a.val.2.2.2)


private def graphEquation
    (em : (Fin x ⊕ Fin (M-x)) ≃ Fin M) (en : (Fin y ⊕ Fin (N-y)) ≃ Fin N)
    (w : (Variables K M N x y → ℂ) × CrossArray K M N) (e : Equations K N x y) : ℂ :=
  let H := fun b a => w.2 ⟨(e.1.1, e.1.2.val, en b, em a), e.1.2.property.symm⟩
  let α := fun r => w.1 (.inl (e.1.2.val, r, e.2.2))
  let β := fun s => w.1 (.inr (e.1.1, e.2.1, s))
  (∑ s, β s * (H (.inl s) (.inl e.2.2) + ∑ r, H (.inl s) (.inr r) * α r)) -
    (∑ r, H (.inr e.2.1) (.inr r) * α r) - H (.inr e.2.1) (.inl e.2.2)

private theorem graphEquation_smooth
    (em : (Fin x ⊕ Fin (M-x)) ≃ Fin M) (en : (Fin y ⊕ Fin (N-y)) ≃ Fin N) :
    ContDiff ℂ 1 (graphEquation (K := K) em en) := by
  unfold graphEquation
  fun_prop

private theorem graphEquation_base
    (em : (Fin x ⊕ Fin (M-x)) ≃ Fin M) (en : (Fin y ⊕ Fin (N-y)) ≃ Fin N)
    (U : LinkIndex K → Matrix (Fin y) (Fin x) ℂ)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) ℂ)
    (z : Variables K M N x y → ℂ) :
    graphEquation em en (z, blockChannel em en U D) = incidenceJacobian M N x y U D z := by
  funext e
  simp [graphEquation, blockChannel, incidenceJacobian]


private theorem graphEquation_feasible (p : DimensionPair M N)
    (em : (Fin p.1.val ⊕ Fin (M-p.1.val)) ≃ Fin M)
    (en : (Fin p.2.val ⊕ Fin (N-p.2.val)) ≃ Fin N)
    (A : CrossArray K M N) (z : Variables K M N p.1.val p.2.val → ℂ)
    (hz : graphEquation em en (z,A) = 0) :
    A ∈ tupleSet ((fun _ => p.1), (fun _ => p.2)) := by
  apply graph_blocks_feasible p em en
    (fun i => Matrix.of fun r a => z (.inl (i,r,a)))
    (fun j => Matrix.of fun b s => z (.inr (j,b,s)))
  intro i j hij H
  ext b a
  have he := sub_eq_zero.mp (congrFun hz (⟨j,i,hij⟩,b,a))
  simpa only [H, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.submatrix_apply, graphEquation] using he.symm

private def splitAxes {d m : ℕ} (h : d ≤ m) : (Fin d ⊕ Fin (m-d)) ≃ Fin m :=
  Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le h])

theorem jacobian_sufficient (K M N : ℕ) (p : DimensionPair M N) : JacobianSufficient K M N p := by
  intro U D h
  let em := splitAxes (Nat.le_of_lt_succ p.1.isLt)
  let en := splitAxes (Nat.le_of_lt_succ p.2.isLt)
  have hv := implicit_range (blockChannel em en U D) (graphEquation em en)
    (graphEquation_smooth em en) _ h (graphEquation_base em en U D)
  have hgood := (generic_exceptional_locus K M N).2.2
  obtain ⟨A, ⟨z,hz⟩, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hv).ne' (ae_restrict_of_ae hgood)
  apply (generic_uniform_iff hg p).mp
  obtain ⟨C,hV,hW⟩ := graphEquation_feasible p em en A z hz
  exact ⟨C,hV,hW⟩


/-- Proposition 3(3), with the geometric sufficiency step proved. -/
theorem modular_rank_attainable (p : DimensionPair M N)
    (U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℤ)
    (D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℤ)
    {q : ℕ} [Fact q.Prime]
    (h : (LinearMap.toMatrix' (incidenceJacobian M N p.1.val p.2.val
      (fun l => (U l).map (Int.castRingHom (ZMod q)))
      (fun l => (D l).map (Int.castRingHom (ZMod q))))).rank =
        Fintype.card (Equations K N p.1.val p.2.val)) :
    Attainable K M N p :=
  jacobian_sufficient K M N p _ _ (modular_jacobian_surjective M N p.1.val p.2.val U D h)

run_cmd do
  for result in #[``jacobian_sufficient, ``modular_rank_attainable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
