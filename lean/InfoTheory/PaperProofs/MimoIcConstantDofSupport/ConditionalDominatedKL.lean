import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal BigOperators

/-- A joint law with uniformly bounded conditional densities and finite output
second moments has finite conditional KL against the standard Gaussian. -/
theorem conditionalReferenceKL_standard_ne_top_of_joint_bound
    {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}
    (P : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure P]
    (B : ℝ) (hB : 0 < B)
    (hdom : P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B))
    (hmom : ∀ i, Integrable (fun p => (p.2 i)^2) P) :
    conditionalReferenceKL P (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤ := by
  let q := vectorGaussianPDF (0 : Fin n → ℝ) 1
  let c : Γ × (Fin n → ℝ) → ℝ := fun p => Real.log B + -Real.log (q p.2)
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hqpos (y) : 0 < q y := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hc : Measurable c := measurable_const.add ((hq.comp measurable_snd).log.neg)
  have hcost : Integrable (fun p : Γ × (Fin n → ℝ) => -Real.log (q p.2)) P := by
    change Integrable (fun p : Γ × (Fin n → ℝ) => -Real.log (vectorGaussianPDF 0 1 p.2)) P
    simp_rw [standard_vector_gaussian_log_density]
    exact integrable_finsetSum _ (fun i _ => (integrable_const _).add ((hmom i).div_const _))
  have hi : Integrable c P := (integrable_const _).add hcost
  have hreference : P.fst.prod (vectorGaussian (0 : Fin n → ℝ) 1) =
      (P.fst.prod volume).withDensity (fun p => ENNReal.ofReal (q p.2)) := by
    rw [vectorGaussian_eq_withDensity _ (by norm_num), prod_withDensity_right]
    exact ENNReal.measurable_ofReal.comp hq
  have hbound : P ≤ (P.fst.prod (vectorGaussian (0 : Fin n → ℝ) 1)).withDensity
      (fun p => ENNReal.ofReal (Real.exp (c p))) := by
    have hmq : Measurable (fun p : Γ × (Fin n → ℝ) => ENNReal.ofReal (q p.2)) := by fun_prop
    have hmc : Measurable (fun p : Γ × (Fin n → ℝ) => ENNReal.ofReal (Real.exp (c p))) := by fun_prop
    rw [hreference, ← withDensity_mul _ hmq hmc]
    apply hdom.trans
    apply withDensity_mono
    filter_upwards [] with p
    change ENNReal.ofReal B ≤ ENNReal.ofReal (q p.2) * ENNReal.ofReal (Real.exp (c p))
    rw [← ENNReal.ofReal_mul (hqpos p.2).le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    rw [← sub_eq_add_neg, Real.exp_sub, Real.exp_log hB, Real.exp_log (hqpos p.2)]
    field_simp [(hqpos p.2).ne']
    exact le_rfl
  have hk := klDiv_le_density_majorant P (P.fst.prod (vectorGaussian (0 : Fin n → ℝ) 1)) c hi hbound
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalReferenceKL_standard_ne_top_of_joint_bound).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalReferenceKL_standard_ne_top_of_joint_bound depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
