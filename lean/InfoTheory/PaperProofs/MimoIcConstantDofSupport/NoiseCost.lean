import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

private theorem noiseCost_standardNormal_abs_moment :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) ∧
      (∫ z, |z| ∂gaussianReal 0 1) ≤ 1 := by
  have h₁ : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    simpa only [id, Real.norm_eq_abs] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).norm
  have h₂ : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hvariance := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun z : ℝ => z) measurable_id.aemeasurable,
    integral_id_gaussianReal] at hvariance
  have hvar : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using hvariance
  refine ⟨h₁, ?_⟩
  calc
    _ ≤ ∫ z : ℝ, (z ^ 2 + 1) / 2 ∂gaussianReal 0 1 := by
      apply integral_mono h₁ ((h₂.add (integrable_const 1)).div_const 2)
      intro z
      change |z| ≤ (z ^ 2 + 1) / 2
      have hs := sq_nonneg (|z| - 1)
      rw [sub_sq, sq_abs] at hs
      linarith
    _ = 1 := by rw [integral_div, integral_add h₂ (integrable_const 1), hvar]; norm_num

/-- Each observation residual has the standard normal law. -/
theorem noiseCost_residualLaw {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] (i : Fin n) :
    (quantizationGaussianJoint scale ν).map
      (fun t => t.2 i - scale * t.1 i) = gaussianReal 0 1 := by
  let G := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have hm : Measurable (fun t : (Fin n → ℝ) × (Fin n → ℝ) =>
      (t.1, fun i => scale * t.1 i + t.2 i)) := by fun_prop
  rw [quantizationGaussianJoint, Measure.map_map (by fun_prop) hm]
  change (ν.prod G).map (fun t => scale * t.1 i + t.2 i - scale * t.1 i) = _
  simp_rw [add_sub_cancel_left]
  have he := (Measure.map_map (measurable_pi_apply i) measurable_snd (μ := ν.prod G)).symm
  change (ν.prod G).map (Function.eval i ∘ Prod.snd) = _
  rw [he, Measure.map_snd_prod, measure_univ, one_smul]
  simp [G, Measure.pi_map_eval]

/-- The coordinatewise absolute residual plus one is integrable and costs at most two per coordinate. -/
theorem noiseCost_integrable_and_integral_le {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] :
    let μ := quantizationGaussianJoint scale ν
    Integrable (fun p => ∑ i, (|p.2 i - scale * p.1 i| + 1)) μ ∧
      (∫ p, ∑ i, (|p.2 i - scale * p.1 i| + 1) ∂μ) ≤ 2 * (n : ℝ) := by
  dsimp only
  let μ := quantizationGaussianJoint scale ν
  have hres (i : Fin n) : MeasurePreserving (fun t => t.2 i - scale * t.1 i) μ (gaussianReal 0 1) :=
    ⟨by fun_prop, noiseCost_residualLaw scale ν i⟩
  have hint (i : Fin n) : Integrable (fun t : (Fin n → ℝ) × (Fin n → ℝ) =>
      |t.2 i - scale * t.1 i|) μ := by
    apply (integrable_map_measure (g := fun z : ℝ => |z|) continuous_abs.measurable.aestronglyMeasurable
      (hres i).measurable.aemeasurable).mp
    rw [(hres i).map_eq]
    exact noiseCost_standardNormal_abs_moment.1
  have hMom (i : Fin n) : (∫ t : (Fin n → ℝ) × (Fin n → ℝ),
      |t.2 i - scale * t.1 i| ∂μ) ≤ 1 := by
    rw [← integral_map (hres i).measurable.aemeasurable continuous_abs.measurable.aestronglyMeasurable,
      (hres i).map_eq]
    exact noiseCost_standardNormal_abs_moment.2
  have hcost (i : Fin n) : Integrable (fun t : (Fin n → ℝ) × (Fin n → ℝ) =>
      |t.2 i - scale * t.1 i| + 1) μ := (hint i).add (integrable_const 1)
  constructor
  · exact integrable_finsetSum _ (fun i _ => hcost i)
  · rw [integral_finsetSum _ (fun i _ => hcost i)]
    calc
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (hint i) (integrable_const 1)]
        simp
        linarith [hMom i]
      _ = 2 * (n : ℝ) := by simp [mul_comm]

open Lean in
run_cmd do
  for decl in #[``noiseCost_residualLaw, ``noiseCost_integrable_and_integral_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
