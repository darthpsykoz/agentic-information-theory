import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectiveProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MultiProjective
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorAlgebraic
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorEquivalence

/-! Lemma 1. Project the homogeneous tensor equations in each block.
The incidence constraints allow more arrays than actual minors, but their
contractions always contain subspaces of the required dimensions. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Set Configuration
open scoped Classical
set_option synthInstance.maxSize 256

theorem tuple_closedness (K M N : ℕ) : TupleClosedness K M N := by
  intro t
  have h := multiProjective_projection projective_projection (tensorSlots t)
    (tensorLocus t) (tensorLocus_algebraic t) (tensorLocus_conic t)
  convert h using 1
  ext A
  exact tupleSet_tensor_iff t A

theorem generic_exceptional_locus (K M N : ℕ) :
    AlgebraicSet (crossMaps ⁻¹' exceptionalCrossLinks K M N) ∧
    crossMaps ⁻¹' exceptionalCrossLinks K M N ≠ univ ∧
    ∀ᵐ A : CrossArray K M N, crossMaps A ∉ exceptionalCrossLinks K M N :=
  exceptional_locus (tuple_closedness K M N)


run_cmd do
  for result in #[``tuple_closedness, ``generic_exceptional_locus] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
