import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeInformationBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectOperational
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFano

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module Matrix
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

/-- The operational direct-side bound, with a constant independent of code,
blocklength and transmit power. -/
theorem physical_code_direct_bound {K M N n L : ℕ} {u : ℕ → ℕ}
    (code : ConstantMimoCode K M N n) (hn : 0 < n) (H : ConstantMimoChannel K M N)
    (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ)
    (horth : ∀ i a b, ∑ x, star (Ψ i a x) * Ψ i b x = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (δ : ℝ) (hδ : 0 < δ)
    (hpsd : ∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      1 - (δ • physicalNoiseMatrix (mimoDirectRealMap H j)) *
        (δ • physicalNoiseMatrix (mimoDirectRealMap H j))ᵀ) :
    let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
    (1 - code.averageError H) * (∑ j, Real.log (code.messages j)) ≤
      (∑ t : Fin L, ∑ j, physicalCodeLayerEntropy code Ψ v j t) +
        (n : ℝ) * ((K : ℝ) * (Real.log 2 + ∑ t : Fin L, layerEntropyLowerConstant (u t.val * 2) v)) := by
  let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
  have hb (j : Fin K) :
      (1-code.averageError H)*Real.log (code.messages j) ≤
        (∑ t : Fin L, physicalCodeLayerEntropy code Ψ v j t) +
          (n : ℝ)*(∑ t : Fin L, layerEntropyLowerConstant (u t.val * 2) v) + Real.log 2 := by
    have hi := physical_code_smoothed_information_le code Ψ horth hspan δ hδ j
    have hle := (mimo_fano code H j).trans
      (mimoMessageObservation_information_le_smoothed code H j δ (hpsd j))
    have hf := (ENNReal.ofReal_le_iff_le_toReal hi.1).mp hle
    linarith [hi.2]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht : Real.log 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith
  dsimp only
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hs ⊢
  rw [Finset.sum_comm] at hs
  nlinarith

open Lean in
run_cmd do
  for decl in #[``physical_code_direct_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
