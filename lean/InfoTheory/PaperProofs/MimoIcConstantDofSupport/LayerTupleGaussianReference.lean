import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Standard-Gaussian reference density of an unequal-width layer tuple. -/
def layerTupleGaussianDensity (width : ℕ → ℕ) (time L : ℕ)
    (x : ∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) : ℝ :=
  ∏ a : Fin L, layerGaussianDensity width time a.val (x a)

theorem layerTupleGaussianDensity_measurable (width : ℕ → ℕ) (time L : ℕ) :
    Measurable (layerTupleGaussianDensity width time L) := by
  unfold layerTupleGaussianDensity layerGaussianDensity vectorGaussianPDF
  fun_prop

theorem layerTupleGaussianDensity_pos (width : ℕ → ℕ) (time L : ℕ)
    (x : ∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) :
    0 < layerTupleGaussianDensity width time L x := by
  unfold layerTupleGaussianDensity layerGaussianDensity vectorGaussianPDF
  exact Finset.prod_pos (fun a _ => Finset.prod_pos (fun t _ =>
    Finset.prod_pos (fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num))))

theorem layerTupleGaussianReference_withDensity (width : ℕ → ℕ) (time L : ℕ) :
    (Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      vectorGaussian (0 : Fin (width a.val) → ℝ) 1))) =
    (Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      (volume : Measure (Fin (width a.val) → ℝ))))).withDensity
      (fun x => ENNReal.ofReal (layerTupleGaussianDensity width time L x)) := by
  let E : ℕ → Type := fun a => Fin time → Fin (width a) → ℝ
  let η : ∀ a, Measure (E a) := fun a => Measure.pi (fun _ : Fin time => volume)
  let q : ∀ a, E a → ℝ := layerGaussianDensity width time
  have hqi (a : ℕ) : Integrable (q a) (η a) := by
    unfold q layerGaussianDensity η
    apply Integrable.fintype_prod
    intro t
    unfold vectorGaussianPDF
    rw [volume_pi]
    exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal _ _)
  have hQ (a : ℕ) : (Measure.pi (fun _ : Fin time => vectorGaussian (0 : Fin (width a) → ℝ) 1)) =
      (η a).withDensity (fun x => ENNReal.ofReal (q a x)) := by
    unfold η q layerGaussianDensity
    have hv : (fun _ : Fin time => vectorGaussian (0 : Fin (width a) → ℝ) 1) =
        (fun _ : Fin time => (volume : Measure (Fin (width a) → ℝ)).withDensity
          (fun x => ENNReal.ofReal (vectorGaussianPDF (0 : Fin (width a) → ℝ) 1 x))) := by
      funext t
      exact vectorGaussian_eq_withDensity _ (by norm_num)
    rw [hv]
    exact dependent_pi_withDensity _ _ _
      (fun t x => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _))
      (fun t => by unfold vectorGaussianPDF; rw [volume_pi]; exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal _ _))
  simp_rw [hQ]
  exact dependent_pi_withDensity _ _ _
    (fun a x => by unfold q layerGaussianDensity vectorGaussianPDF; exact Finset.prod_nonneg (fun t _ => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _))) (fun a => hqi a.val)

open Lean in
run_cmd do
  for decl in #[``layerTupleGaussianDensity_measurable, ``layerTupleGaussianDensity_pos,
      ``layerTupleGaussianReference_withDensity] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
