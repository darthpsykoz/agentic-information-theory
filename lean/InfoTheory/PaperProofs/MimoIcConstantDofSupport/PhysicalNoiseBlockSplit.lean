import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalNoiseSplit

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- Actual complex input noise under T plus an independent residual produces
one standard complex output's real quadrature law (variance 1/2 each). -/
theorem physical_noise_split_half {K M m : ℕ} (j : Fin K)
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      ((tinNoiseLaw K M).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))).map
        (fun z i => δ * T
          (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i +
          (Real.sqrt 2)⁻¹ * ∑ y, z.2 y * B i y) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 (1/2)) := by
  obtain ⟨B,hB⟩ := physical_noise_split j T δ hpsd
  let c := (Real.sqrt 2)⁻¹
  let f : (TinNoiseIndex K M → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun z i => δ * Real.sqrt 2 * T
      (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i +
      ∑ y, z.2 y * B i y
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun x i => c*x i
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hfun : (fun (z : (TinNoiseIndex K M → ℝ) × (Fin m → ℝ)) i => δ * T
      (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i +
      (Real.sqrt 2)⁻¹ * ∑ y, z.2 y * B i y) = g ∘ f := by
    funext z i
    dsimp [f,g,c]
    have hroot : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hroot]
    simp [mul_comm, add_comm]
    ring
  refine ⟨B,?_⟩
  rw [hfun, ← Measure.map_map hg hf, show ((tinNoiseLaw K M).prod
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1))).map f = _ from hB,
    Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => c*x)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_one, mul_one]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    change c^2 = (1/2 : ℝ)
    dsimp [c]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith

/-- The same physical noise split works iid at every time for all finite block
lengths, with B independent of the block length. -/
theorem physical_noise_split_half_all_blocks {K M m : ℕ} (j : Fin K)
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => (tinNoiseLaw K M).prod
        (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))).map
        (fun z t i => δ * T
          (fun b => ((z t).1 (j,b,false) : ℂ) + ((z t).1 (j,b,true) : ℂ)*Complex.I) i +
          (Real.sqrt 2)⁻¹ * ∑ y, (z t).2 y * B i y) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 (1/2))) := by
  obtain ⟨B,hB⟩ := physical_noise_split_half j T δ hpsd
  refine ⟨B,?_⟩
  intro n
  have hf : Measurable (fun z : (TinNoiseIndex K M → ℝ) × (Fin m → ℝ) => fun i => δ * T
      (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i +
      (Real.sqrt 2)⁻¹ * ∑ y, z.2 y * B i y) := by fun_prop
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  congr 1
  funext t
  exact hB

open Lean in
run_cmd do
  for decl in #[``physical_noise_split_half, ``physical_noise_split_half_all_blocks] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
