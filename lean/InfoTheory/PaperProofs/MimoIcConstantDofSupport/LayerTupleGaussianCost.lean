import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTupleGaussianReference

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

theorem layerTupleGaussianCost_integrable (width : ℕ → ℕ) (time L : ℕ)
    (μ : Measure (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ)) [IsProbabilityMeasure μ]
    (hmom : ∀ a : Fin L, ∀ t : Fin time, ∀ i : Fin (width a.val),
      Integrable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x a t i)^2) μ) :
    Integrable (fun x => -Real.log (layerTupleGaussianDensity width time L x)) μ := by
  have he (x : ∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) :
      -Real.log (layerTupleGaussianDensity width time L x) =
        ∑ a : Fin L, layerGaussianCost width time a.val (x a) := by
    unfold layerTupleGaussianDensity
    have hp (a : Fin L) : layerGaussianDensity width time a.val (x a) ≠ 0 := by
      unfold layerGaussianDensity vectorGaussianPDF
      exact (Finset.prod_pos (fun t _ => Finset.prod_pos
        (fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)))).ne'
    rw [Real.log_prod (fun a _ => hp a), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun a _ => (layerGaussianCost_eq_log_density width time a.val (x a)).symm)
  simp_rw [he]
  exact integrable_finsetSum _ (fun a _ => layerGaussianCost_integrable width time L μ hmom a)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``layerTupleGaussianCost_integrable).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "layerTupleGaussianCost_integrable depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
