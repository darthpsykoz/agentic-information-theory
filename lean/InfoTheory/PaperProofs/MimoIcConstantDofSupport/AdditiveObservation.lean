import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SignalChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SignalLaw

/-! The additive-interference consequence of Lemma 5, proved by data processing
and the chain rule for KL without subtracting infinite quantities. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The law of (X, λ g(X) + (λ J + G)) under independent X, J, and standard G. -/
noncomputable def additiveObservation (scale : ℝ) (g : X → Fin n → ℝ)
    (μ : Measure X) (ν : Measure (Fin n → ℝ)) : Measure (X × (Fin n → ℝ)) :=
  ((quantizationGaussianJoint scale ν).prod μ).map
    (fun t => (t.2, fun i => scale * g t.2 i + t.1.2 i))

/-- Splitting the signal into an independent input and interference. -/
theorem additiveObservation_chain (scale : ℝ) (g : X → Fin n → ℝ) (hg : Measurable g)
    (μ : Measure X) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointMutualInformation
      (quantizationGaussianJoint scale ((μ.prod ν).map (fun t => g t.1 + t.2))) ≤
      jointMutualInformation (quantizationGaussianJoint scale ν) +
        jointMutualInformation (additiveObservation scale g μ ν) := by
  let R := quantizationGaussianJoint scale ν
  let s := fun (x : X) (y : Fin n → ℝ) i => scale * g x i + y i
  have hs : Measurable (fun t : X × (Fin n → ℝ) => s t.1 t.2) := by unfold s; fun_prop
  let P := independentShiftJoint R μ s
  have : IsProbabilityMeasure P := independentShiftJoint_probability R μ s hs
  have hm : Measurable (fun t : ((Fin n → ℝ) × (Fin n → ℝ)) × X =>
      (t.1.1, t.2, s t.2 t.1.2)) := by unfold s; fun_prop
  have hfst : R.map Prod.fst = ν := by
    rw [show R = ν ⊗ₘ standardGaussianObservationKernel scale from
      quantizationGaussianJoint_eq_compProd scale ν]
    exact Measure.fst_compProd _ _
  have hi : P.map (fun t => (t.1, t.2.1)) = ν.prod μ := by
    rw [show P = independentShiftJoint R μ s from rfl,
      independentShiftJoint_map_input R μ s hs, hfst]
  have h := jointMutualInformation_signal_le P ν μ hi (fun x j => g x + j) (by fun_prop)
  have hout : P.map Prod.snd = additiveObservation scale g μ ν := by
    unfold P independentShiftJoint
    rw [Measure.map_map measurable_snd hm]
    rfl
  have hv : P.map (fun t => (g t.2.1 + t.1, t.2.2)) =
      quantizationGaussianJoint scale ((μ.prod ν).map (fun t => g t.1 + t.2)) := by
    unfold P independentShiftJoint
    rw [Measure.map_map (by fun_prop) hm]
    exact quantizationGaussianJoint_add_signal g hg μ ν scale
  rw [hv, hout] at h
  exact h.trans (add_le_add (independentShiftJoint_information_le R μ s hs) le_rfl)


/-- Lemma 5, consequence for independent X and J and bounded V = g(X) + J and J.
Measurability suffices in place of linearity. Nonpositive rate lower bounds are
encoded by zero in the extended nonnegative reals. -/
theorem additiveObservation_lowerBound (scale : ℝ) (g : X → Fin n → ℝ) (hg : Measurable g)
    (μ : Measure X) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B C : ℝ) (hJ : ∀ᵐ j ∂ν, ∀ i, |j i| ≤ B)
    (hV : ∀ᵐ t ∂μ.prod ν, ∀ i, |(g t.1 + t.2) i| ≤ C) :
    ENNReal.ofReal (floorQuantizedEntropy scale ((μ.prod ν).map (fun t => g t.1 + t.2)) -
       floorQuantizedEntropy scale ν - 2 * gaussianQuantizationConstant n) ≤
      jointMutualInformation (additiveObservation scale g μ ν) := by
  let f : X × (Fin n → ℝ) → (Fin n → ℝ) := fun t => g t.1 + t.2
  have hf : Measurable f := by unfold f; fun_prop
  let σ := (μ.prod ν).map f
  have : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hb : ∀ᵐ v ∂σ, ∀ i, |v i| ≤ C := by
    apply (ae_map_iff hf.aemeasurable ?_).mpr hV
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (f := fun v : Fin n → ℝ => |v i|) (by fun_prop) measurable_const
  obtain ⟨hj, hj'⟩ := floorQuantizedGaussian_estimate scale ν B hJ
  obtain ⟨_, hv⟩ := floorQuantizedGaussian_estimate scale σ C hb
  by_cases hi : jointMutualInformation (additiveObservation scale g μ ν) = ∞
  · rw [hi]; exact le_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hj, hi⟩)
    (additiveObservation_chain scale g hg μ ν)
  rw [ENNReal.toReal_add hj hi] at h
  apply (ENNReal.ofReal_le_iff_le_toReal hi).mpr
  change (jointMutualInformation (quantizationGaussianJoint scale σ)).toReal ≤ _ at h
  change floorQuantizedEntropy scale σ - _ - _ ≤ _
  linarith [(abs_le.mp hj').2, (abs_le.mp hv).1]


run_cmd do
  for result in #[``additiveObservation_chain, ``additiveObservation_lowerBound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
