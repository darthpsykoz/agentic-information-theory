import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CompactSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin

/-! The rate step of Proposition 2 with a common power scaling and one
fixed projection at each receiver. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {K M N n : ℕ}

/-- Input plus projected interference before adding the physical noise. -/
def projectedTotalLaw (H : ConstantMimoChannel K M N) (j : Fin K)
    (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ)) (μ : Fin K → Measure (Fin M → ℂ)) :=
  ((μ j).prod (projectedCrossLaw H j T μ)).map (fun t => projectedDirect H j T t.1 + t.2)


set_option maxHeartbeats 800000 in
theorem projected_dimension_rate (H : ConstantMimoChannel K M N)
    (T : Fin K → (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ))
    (μ : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, IsCompact (μ i).support)
    (hnoise : ∀ j, (tinNoiseLaw K N).map (fun z => Real.sqrt 2 • T j
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (d : ℝ) (hd : 0 ≤ d) (β γ : Fin K → ℝ)
    (hβ : ∀ j, IsExactDimensional (projectedCrossLaw H j (T j) μ) (β j))
    (hγ : ∀ j, γ j ≤ liminf (fun s : ℝ =>
      floorQuantizedEntropy s (projectedTotalLaw H j (T j) μ) / Real.log s) atTop)
    (hgap : ∀ j, 2*d < γ j - β j) :
    ∀ᶠ P : ℝ in atTop, symmetricRate H P d := by
  obtain ⟨c, hc, hcost⟩ := scaled_power_control μ hμ
  have he (j : Fin K) : ∀ᶠ P : ℝ in atTop, ENNReal.ofReal (d * Real.log P) <
      jointMutualInformation (tinJointLaw H (scaledInputs μ (Real.sqrt (P/c))) j) := by
    have hg : Continuous (projectedDirect H j (T j)) := by
      unfold projectedDirect
      apply (T j).continuous_of_finiteDimensional.comp
      fun_prop
    have hI : IsCompact (projectedCrossLaw H j (T j) μ).support := by
      refine compact_signal_image (fun i : {i : Fin K // i ≠ j} => μ i.val)
        (fun i => hμ i.val) (projectedCross H j (T j)) ?_
      unfold projectedCross
      apply (T j).continuous_of_finiteDimensional.comp
      fun_prop

    have hr := compact_projection_rate _ hg (μ j) _ (hμ j) hI
      (β j) (γ j) c d (hβ j) (hγ j) hc hd (hgap j)
    filter_upwards [hr, eventually_gt_atTop (0 : ℝ)] with P hrate hP
    exact hrate.trans_le (projectedTin_information_le H j (T j) μ (Real.sqrt (P/c)) (by positivity) (hnoise j))
  filter_upwards [Filter.eventually_all.mpr he, eventually_gt_atTop (0 : ℝ)] with P hrate hP
  exact treating_interference_as_noise H (scaledInputs μ (Real.sqrt (P/c))) P (hcost P hP)
    _ (fun j _ => hrate j)


run_cmd do
  for result in #[``projected_dimension_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
