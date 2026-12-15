import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullCard
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalConverseReduction

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- The top-first layer indexed by the reverse of an ascending hull edge has
exactly the same width and slope as that edge. -/
theorem reverse_hull_width_cost {M N L : ℕ} (v : ℕ → DimensionPair M N) (i : Fin L)
    (hx : (v i.val).1.val ≤ (v (i.val+1)).1.val) :
    (flagInputWidth (reverseHullLower L v) (reverseHullUpper L v) i.rev.val : ℝ) = layerWidth v i.val ∧
    Configuration.edgeSlope (reverseHullLower L v i.rev.val) (reverseHullUpper L v i.rev.val) =
      layerCost v i.val := by
  have ha : L - 1 - (L - (i.val+1)) = i.val := by have := i.isLt; omega
  have hb : L - (L - (i.val+1)) = i.val+1 := by have := i.isLt; omega
  simp only [Fin.val_rev, flagInputWidth, reverseHullLower, reverseHullUpper, layerWidth,
    layerX, layerCost, ha, hb, and_true]
  exact Nat.cast_sub hx

/-- Converting a top-first finite sum to the ascending hull order. -/
theorem reverse_hull_sum {L : ℕ} (f : Fin L → ℝ) :
    (∑ i : Fin L, f i.rev) = ∑ i : Fin L, f i := by
  simpa using (Fintype.sum_equiv Fin.revPerm (fun i => f i.rev) f (by intro i; simp))

open Lean in
run_cmd do
  for decl in #[``reverse_hull_width_cost, ``reverse_hull_sum] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
