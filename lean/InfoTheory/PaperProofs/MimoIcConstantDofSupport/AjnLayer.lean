import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalLayer
import Mathlib.LinearAlgebra.Pi

/-! The cited AJN inequality and its conditional single-layer application. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal ProbabilityTheory

/-- Canonical Lebesgue density and differential entropy in real coordinates. -/
def ajnDensity {n : ℕ} (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  (μ.rnDeriv volume x).toReal

def ajnDifferentialEntropy {n : ℕ} (μ : Measure (Fin n → ℝ)) : ℝ :=
  -(∫ x, ajnDensity μ x * Real.log (ajnDensity μ x) ∂volume)

/-- AJN Definition 5, with (7) and finite second moment; probability is an
explicit typeclass at the point of application. -/
def AjnAdmissible {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  μ ≪ volume ∧
    Integrable (fun x => ajnDensity μ x * Real.log (1 + ajnDensity μ x)) volume ∧
    Integrable (fun x => ‖x‖^2) μ

/-- The exact zero-mean restriction in AJN Definition 5. -/
def AjnCenteredAdmissible {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  AjnAdmissible μ ∧ (∫ x, x ∂μ) = 0

/-- The finite real BL-EPI datum, specialized to equal input and output block
sizes. The output block dimension may be zero, as allowed in AJN Def. 2. -/
def AjnLayerGeometry {k j r s : ℕ} (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) : Prop :=
  0 < k ∧ 0 < j ∧ 0 < r ∧ (∀ i, 0 ≤ d i) ∧ (∀ t, 0 ≤ c t) ∧
  (∀ t, Function.Surjective (L t)) ∧
  (∀ U : Fin k → Submodule ℝ (Fin r → ℝ),
    (∑ i, d i * (finrank ℝ (U i) : ℝ)) ≤
      ∑ t, c t * (finrank ℝ ((Submodule.pi Set.univ U).map (L t)) : ℝ)) ∧
  (∑ i, d i * r) = ∑ t, c t * s

/-- CITED: Anantharam--Jog--Nair, IEEE Trans. Inf. Theory 68 (2022),
Theorems 3--4 and Definitions 1--8; author version arXiv:1901.06619v2,
(7), (12), (14)--(15). This is only the finite equal-block-size real case,
with independent probability laws and the source's zero-mean restriction.
The constant depends only on the datum, uniformly over admissible inputs. -/
def Ajn2022FiniteRealLayer : Prop :=
  ∀ (k j r s : ℕ)
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ), AjnLayerGeometry L d c →
      ∃ C : ℝ, ∀ (μ : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (μ i)],
        (∀ i, AjnCenteredAdmissible (μ i)) →
          (∑ i, d i * ajnDifferentialEntropy (μ i)) ≤
            C + ∑ t, c t * ajnDifferentialEntropy ((Measure.pi μ).map (L t))

/-- A single AJN constant chosen from the datum, independently of all input laws. -/
def ajnLayerConstant {k j r s : ℕ}
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer) : ℝ :=
  Classical.choose (hAJN k j r s L d c hgeom)

/-- AJN plus conditional independence yields the integrated layer inequality
when the actual conditional input laws are centered and admissible, and the
reference entropies agree a.e. with the Lebesgue differential entropies.
The centered and identification conditions are stated explicitly; this
lemma does not silently add either assertion to the cited result. -/
theorem ajn_centered_conditional_layer {k j r s : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (L : Fin j → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (d : Fin k → ℝ) (c : Fin j → ℝ) (hgeom : AjnLayerGeometry L d c)
    (hAJN : Ajn2022FiniteRealLayer)
    (R : Fin k → Measure (Γ × (Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (Q : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (Q i)]
    (T : Fin j → Measure (Fin s → ℝ)) [∀ t, IsProbabilityMeasure (T t)]
    (ci : Fin k → (Fin r → ℝ) → ℝ) (co : Fin j → (Fin s → ℝ) → ℝ)
    (hci : ∀ i, Measurable (ci i)) (hco : ∀ t, Measurable (co t))
    (hici : ∀ i, Integrable (ci i) (R i).snd)
    (hico : ∀ t, Integrable (co t) (usersOutputJoint R (L t)).snd)
    (hKi : ∀ i, conditionalReferenceKL (R i) (Q i) ≠ ⊤)
    (hKo : ∀ t, conditionalReferenceKL (usersOutputJoint R (L t)) (T t) ≠ ⊤)
    (hadmit : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst),
      ∀ i, AjnCenteredAdmissible ((R i).condKernel (γ i)))
    (hin : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst), ∀ i,
      referenceMeasureEntropy ((R i).condKernel (γ i)) (Q i) (ci i) =
        ajnDifferentialEntropy ((R i).condKernel (γ i)))
    (hout : ∀ᵐ γ ∂Measure.pi (fun i => (R i).fst), ∀ t,
      referenceMeasureEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t)) (T t) (co t) =
        ajnDifferentialEntropy ((Measure.pi fun i => (R i).condKernel (γ i)).map (L t))) :
    (∑ i, d i * conditionalReferenceEntropy (R i) (Q i) (ci i)) ≤
      ajnLayerConstant L d c hgeom hAJN +
        ∑ t, c t * conditionalReferenceEntropy (usersOutputJoint R (L t)) (T t) (co t) := by
  have hC := Classical.choose_spec (hAJN k j r s L d c hgeom)
  apply integrate_conditional_layer R Q T (fun t => L t)
    (fun t => (L t).continuous_of_finiteDimensional.measurable) ci co hci hco hici hico hKi hKo d c (ajnLayerConstant L d c hgeom hAJN)
  filter_upwards [hadmit,hin,hout] with γ hγ hi ho
  let μ : Fin k → Measure (Fin r → ℝ) := fun i => (R i).condKernel (γ i)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => inferInstance
  have h := hC μ hγ
  simpa only [hi,ho,ajnLayerConstant] using h

open Lean in
run_cmd do
  for decl in #[``ajn_centered_conditional_layer] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
