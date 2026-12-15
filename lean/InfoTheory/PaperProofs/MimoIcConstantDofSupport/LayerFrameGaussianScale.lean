import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameGaussian

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- Scaling complex iid noise by √ε gives independent frame quadratures,
each with variance ε/2. -/
theorem layerFrameGaussian_scaled {u : ℕ → ℕ} {L K M : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (tinNoiseLaw K M).map (fun (z : TinNoiseIndex K M → ℝ) (q : layerFrameIndex u L × Fin 2) =>
      Real.sqrt ε * realFrame (fun a => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm a))
        (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)
        (layerQuadratureEquiv u L q)) =
      Measure.pi (fun _ : layerFrameIndex u L × Fin 2 => gaussianReal 0 ⟨ε/2, by positivity⟩) := by
  let c := Real.sqrt ε / Real.sqrt 2
  let f : (TinNoiseIndex K M → ℝ) → (layerFrameIndex u L × Fin 2 → ℝ) :=
    fun z q => Real.sqrt 2 * realFrame (fun a => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm a))
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) (layerQuadratureEquiv u L q)
  have hf : Measurable f := by unfold f; fun_prop
  have hcm : Measurable (fun x : layerFrameIndex u L × Fin 2 → ℝ => fun q => c*x q) := by fun_prop
  have hscale : (fun (z : TinNoiseIndex K M → ℝ) q => Real.sqrt ε * realFrame
      (fun a => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm a))
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) (layerQuadratureEquiv u L q)) =
      (fun x : layerFrameIndex u L × Fin 2 → ℝ => fun q => c*x q) ∘ f := by
    funext z q
    dsimp [c,f]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    simp [mul_comm]
  rw [hscale, ← Measure.map_map hcm hf, show (tinNoiseLaw K M).map f = _ from layerFrameGaussian_standard j Φ hΦ,
    Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => c*x)).aemeasurable)]
  congr 1
  funext q
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_one, mul_one]
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hε' := Real.sq_sqrt hε
    change c^2 = ε/2
    dsimp [c]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``layerFrameGaussian_scaled).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "layerFrameGaussian_scaled depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
