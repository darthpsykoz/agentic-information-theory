import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossSplitLaw

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- The operational interference plus receiver noise has the same law as
physical cross interference from independently smoothed user inputs, plus an
independent reserved Gaussian block and an independent Gaussian residual. -/
theorem mimoNoisyInterferenceLaw_split {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    ∃ B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ,
      mimoNoisyInterferenceLaw code H j =
        ((mimoSmoothedCrossLaw code H j δ).prod
          (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (mimoQuadratureCount N) ⊕
            Fin (mimoQuadratureCount N) => gaussianReal 0 1)).map
          (fun z t i => z.1 t i + ((1/2 : ℝ) * z.2 t (.inl i) +
            (Real.sqrt 2)⁻¹ * ∑ y, z.2 t (.inr y) * B i y)) := by
  obtain ⟨B,hB⟩ := mimoCrossUserNoise_reserved_half_blocks H j δ hpsd
  refine ⟨B,?_⟩
  let X := Measure.pi (mimoCodeUserLaw code)
  let U := Measure.pi (fun _ : Fin K => tinNoiseLaw K M)
  let W := Measure.pi (fun _ : Fin n => U)
  let V₀ := Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1)
  let V := Measure.pi (fun _ : Fin n => V₀)
  let Q := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)))
  let A : (Fin K → Fin n → Fin M → ℂ) → _ := fun x t =>
    mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => x i t))
  let b : (Fin n → Fin K → TinNoiseIndex K M → ℝ) ×
      (Fin n → Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ) → _ := fun z t i =>
    δ * mimoCrossPackedMap H j (fun q => (mimoCrossUserNoiseQuadratures j (z.1 t) (q,false) : ℂ) +
      (mimoCrossUserNoiseQuadratures j (z.1 t) (q,true) : ℂ)*Complex.I) i +
      ((1/2 : ℝ) * z.2 t (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, z.2 t (.inr y) * B i y)
  have hA : Measurable A := by unfold A mimoPackCrossInputs; fun_prop
  have hb : Measurable b := by unfold b mimoCrossUserNoiseQuadratures; fun_prop
  have hsplit : (Measure.pi (fun _ : Fin n => U.prod V₀)).map (fun z => (fun t => (z t).1, fun t => (z t).2)) = W.prod V :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin n => U) (fun _ : Fin n => V₀)).map_eq
  have hnoise : (W.prod V).map b = Q := by
    rw [← hsplit, Measure.map_map hb (by fun_prop)]
    exact hB n
  have hclean : X.map A = mimoInterferenceLaw code H j := (mimoInterferenceLaw_eq_codeInputs code H j).symm
  have hsource : ((X.prod W).prod V).map (fun z => (A z.1.1, b (z.1.2,z.2))) =
      (mimoInterferenceLaw code H j).prod Q := by
    calc
      _ = (X.prod (W.prod V)).map (Prod.map A b) := by
        rw [← Measure.prodAssoc_prod, Measure.map_map (hA.prodMap hb) (by fun_prop)]
        rfl
      _ = _ := by rw [← Measure.map_prod_map X (W.prod V) hA hb, hclean, hnoise]
  let s : ((Fin K → Fin n → Fin M → ℂ) × (Fin n → Fin K → TinNoiseIndex K M → ℝ)) → _ := fun z t =>
    A z.1 t + δ • mimoCrossPackedMap H j (fun q => (mimoCrossUserNoiseQuadratures j (z.2 t) (q,false) : ℂ) +
      (mimoCrossUserNoiseQuadratures j (z.2 t) (q,true) : ℂ)*Complex.I)
  have hs : Measurable s := by unfold s A mimoPackCrossInputs mimoCrossUserNoiseQuadratures; fun_prop
  have hp := Measure.map_prod_map (X.prod W) V hs measurable_id
  rw [Measure.map_id] at hp
  rw [mimoSmoothedCrossLaw_eq_draw code H j δ hδ]
  change mimoNoisyInterferenceLaw code H j = (((X.prod W).map s).prod V).map _
  unfold mimoNoisyInterferenceLaw
  change ((mimoInterferenceLaw code H j).prod Q).map _ = _
  rw [← hsource, Measure.map_map (by fun_prop) (by fun_prop), hp,
    Measure.map_map (by fun_prop) (hs.prodMap measurable_id)]
  congr 1
  funext z t i
  dsimp [Function.comp_def, Prod.map, s, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  abel

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoNoisyInterferenceLaw_split).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoNoisyInterferenceLaw_split depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
