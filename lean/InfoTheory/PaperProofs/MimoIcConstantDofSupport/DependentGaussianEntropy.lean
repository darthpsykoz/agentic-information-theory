import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChainSteps

/-! Canonical Radon–Nikodym entropy of unequal-width Gaussian-reference tuples. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

/-- Lebesgue entropy defined from the canonical Radon–Nikodym density. -/
def canonicalDensityEntropy {X : Type*} [MeasurableSpace X] (η μ : Measure X) : ℝ :=
  -(∫ x, (μ.rnDeriv η x).toReal * Real.log ((μ.rnDeriv η x).toReal) ∂η)

/-- Absolute continuity and finite mass provide a real-valued RN density. -/
theorem canonicalDensity_representation {X : Type*} [MeasurableSpace X]
    (η μ : Measure X) [SigmaFinite η] [IsProbabilityMeasure μ] (h : μ ≪ η) :
    μ = η.withDensity (fun x => ENNReal.ofReal ((μ.rnDeriv η x).toReal)) := by
  calc
    μ = η.withDensity (μ.rnDeriv η) := (Measure.withDensity_rnDeriv_eq μ η h).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top μ η] with x hx
      exact (ENNReal.ofReal_toReal hx).symm

/-- Canonical tuple entropy is the sum of the actual past-conditioned reference
entropies whenever each positive reference density and stepwise KL is finite. -/
theorem canonical_dependent_layer_entropy_of_steps
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (η : ∀ i, Measure (E i)) [∀ i, SigmaFinite (η i)]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (q : ∀ i, E i → ℝ) (hq : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 < q i x)
    (hqi : ∀ i, Integrable (q i) (η i))
    (hQ : ∀ i, Q i = (η i).withDensity (fun x => ENNReal.ofReal (q i x)))
    (n : ℕ) (μ : Measure (∀ i : Fin n, E i.val)) [IsProbabilityMeasure μ]
    (hi : ∀ i : Fin n, Integrable (fun x : (∀ i : Fin n, E i.val) => -Real.log (q i.val (x i))) μ)
    (hsteps : ∀ t : Fin n, conditionalReferenceKL (dependentLayerPastJoint (unitReferenceJoint μ) t) (Q t.val) ≠ ⊤) :
    μ ≪ Measure.pi (fun i : Fin n => η i.val) ∧
    Integrable (fun x => (μ.rnDeriv (Measure.pi (fun i : Fin n => η i.val)) x).toReal *
      Real.log ((μ.rnDeriv (Measure.pi (fun i : Fin n => η i.val)) x).toReal)) (Measure.pi (fun i : Fin n => η i.val)) ∧
    canonicalDensityEntropy (Measure.pi (fun i : Fin n => η i.val)) μ =
      ∑ t : Fin n, conditionalReferenceEntropy (dependentLayerPastJoint (unitReferenceJoint μ) t)
        (Q t.val) (fun x => -Real.log (q t.val x)) := by
  let τ := Measure.pi (fun i : Fin n => η i.val)
  let ν := Measure.pi (fun i : Fin n => Q i.val)
  let ρ : (∀ i : Fin n, E i.val) → ℝ := fun x => ∏ i, q i.val (x i)
  have hν : ν = τ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    simp_rw [ν,hQ]
    exact dependent_pi_withDensity _ _ _ (fun i x => (hq0 i.val x).le) (fun i => hqi i.val)
  have hkl := dependent_layer_kl_finite_of_steps E n (unitReferenceJoint μ) Q hsteps
  rw [unitReferenceJoint_kl] at hkl
  have hvac : ν ≪ τ := by rw [hν]; exact withDensity_absolutelyContinuous τ _
  have hac : μ ≪ τ := (klDiv_ne_top_iff.mp hkl).1.trans hvac
  let g := fun x => (μ.rnDeriv τ x).toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ τ).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hμ : μ = τ.withDensity (fun x => ENNReal.ofReal (g x)) := canonicalDensity_representation τ μ hac
  have hr := dependent_layer_density_entropy_of_steps E η Q q hq hq0 hqi hQ n μ g hg hg0 hμ hi hsteps
  exact ⟨hac,hr.1,hr.2⟩

/-- Standard Gaussian reference density for one layer across all channel times. -/
def layerGaussianDensity (width : ℕ → ℕ) (time : ℕ) (a : ℕ)
    (x : Fin time → Fin (width a) → ℝ) : ℝ :=
  ∏ t, vectorGaussianPDF (0 : Fin (width a) → ℝ) 1 (x t)

/-- Canonical joint density entropy for real layers with arbitrary widths and
finite block length, from stepwise finite KL and coordinate second moments. -/
theorem canonical_gaussian_layer_entropy_of_steps
    (width : ℕ → ℕ) (time L : ℕ)
    (μ : Measure (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ)) [IsProbabilityMeasure μ]
    (hmom : ∀ a : Fin L, ∀ t : Fin time, ∀ j : Fin (width a.val),
      Integrable (fun x : (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) => (x a t j)^2) μ)
    (hsteps : ∀ a : Fin L, conditionalReferenceKL (dependentLayerPastJoint (E := fun a => Fin time → Fin (width a) → ℝ) (unitReferenceJoint μ) a)
      (Measure.pi (fun _ : Fin time => vectorGaussian (0 : Fin (width a.val) → ℝ) 1)) ≠ ⊤) :
    let η := Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      (volume : Measure (Fin (width a.val) → ℝ))))
    μ ≪ η ∧
    Integrable (fun x => (μ.rnDeriv η x).toReal * Real.log ((μ.rnDeriv η x).toReal)) η ∧
    canonicalDensityEntropy η μ = ∑ a : Fin L,
      conditionalReferenceEntropy (dependentLayerPastJoint (E := fun a => Fin time → Fin (width a) → ℝ) (unitReferenceJoint μ) a)
        (Measure.pi (fun _ : Fin time => vectorGaussian (0 : Fin (width a.val) → ℝ) 1))
        (fun x : Fin time → Fin (width a.val) → ℝ => -Real.log (layerGaussianDensity width time a.val x)) := by
  let E : ℕ → Type := fun a => Fin time → Fin (width a) → ℝ
  let η : ∀ a, Measure (E a) := fun a => Measure.pi (fun _ : Fin time => volume)
  let Q : ∀ a, Measure (E a) := fun a => Measure.pi (fun _ : Fin time => vectorGaussian (0 : Fin (width a) → ℝ) 1)
  let q : ∀ a, E a → ℝ := layerGaussianDensity width time
  have hq (a : ℕ) : Measurable (q a) := by
    unfold q layerGaussianDensity vectorGaussianPDF
    fun_prop
  have hq0 (a : ℕ) (x : E a) : 0 < q a x := by
    unfold q layerGaussianDensity vectorGaussianPDF
    exact Finset.prod_pos (fun t _ => Finset.prod_pos (fun j _ => gaussianPDFReal_pos _ _ _ (by norm_num)))
  have hqi (a : ℕ) : Integrable (q a) (η a) := by
    unfold q layerGaussianDensity η
    apply Integrable.fintype_prod
    intro t
    unfold vectorGaussianPDF
    rw [volume_pi]
    exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal _ _)
  have hQ (a : ℕ) : Q a = (η a).withDensity (fun x => ENNReal.ofReal (q a x)) := by
    unfold Q η q layerGaussianDensity
    have hv : (fun _ : Fin time => vectorGaussian (0 : Fin (width a) → ℝ) 1) =
        (fun _ : Fin time => (volume : Measure (Fin (width a) → ℝ)).withDensity
          (fun x => ENNReal.ofReal (vectorGaussianPDF (0 : Fin (width a) → ℝ) 1 x))) := by
      funext t
      exact vectorGaussian_eq_withDensity _ (by norm_num)
    rw [hv]
    exact dependent_pi_withDensity _ _ _
      (fun t x => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg _ _ _))
      (fun t => by unfold vectorGaussianPDF; rw [volume_pi]; exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal _ _))
  have hi (a : Fin L) : Integrable (fun x : (∀ a : Fin L, E a.val) => -Real.log (q a.val (x a))) μ := by
    have he (x : ∀ a : Fin L, E a.val) : -Real.log (q a.val (x a)) =
        ∑ t : Fin time, ∑ j : Fin (width a.val),
          ((1/2 : ℝ) * Real.log (2*Real.pi) + (x a t j)^2/2) := by
      unfold q layerGaussianDensity
      have hp (t : Fin time) : vectorGaussianPDF (0 : Fin (width a.val) → ℝ) 1 (x a t) ≠ 0 := by
        unfold vectorGaussianPDF
        exact (Finset.prod_pos (fun j _ => gaussianPDFReal_pos _ _ _ (by norm_num))).ne'
      rw [Real.log_prod (fun t _ => hp t), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun t _ => standard_vector_gaussian_log_density (x a t))
    simp_rw [he]
    exact integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun j _ =>
      (integrable_const _).add ((hmom a t j).div_const _)))
  exact canonical_dependent_layer_entropy_of_steps E η Q q hq hq0 hqi hQ L μ hi hsteps

open Lean in
run_cmd do
  for decl in #[``canonicalDensity_representation, ``canonical_dependent_layer_entropy_of_steps, ``canonical_gaussian_layer_entropy_of_steps] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
