import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianSufficiency
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianNecessary
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianGeneric

/-! Full Jacobian test and genericity of the good blocks in Proposition 3(1). -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

theorem jacobian_criterion {K M N : ℕ} (p : DimensionPair M N) :
    Attainable K M N p ↔
      ∃ (U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℂ)
        (D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℂ),
        Function.Surjective (incidenceJacobian M N p.1.val p.2.val U D) :=
  ⟨jacobian_necessary p, fun ⟨U, D, h⟩ => jacobian_sufficient K M N p U D h⟩

theorem jacobian_generic {K M N : ℕ} (p : DimensionPair M N) (hp : Attainable K M N p) :
    AlgebraicSet (badJacobianBlocks K M N p.1.val p.2.val) ∧
      badJacobianBlocks K M N p.1.val p.2.val ≠ Set.univ := by
  obtain ⟨U, D, h⟩ := (jacobian_criterion p).mp hp
  exact ⟨badJacobianBlocks_algebraic _ _ _ _ _, badJacobianBlocks_proper _ _ _ _ _ U D h⟩


run_cmd do
  for result in #[``jacobian_criterion, ``jacobian_generic] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
