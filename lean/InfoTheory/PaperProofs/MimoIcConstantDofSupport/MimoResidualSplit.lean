import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoSplitOutputNoise

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

def mimoReservedCrossLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
  ((mimoSmoothedCrossLaw code H j δ).prod (Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1)).map
      (fun z t i => z.1 t i + (1/2 : ℝ) * z.2 t i)

def mimoResidualOutputLaw {N n : ℕ} (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) :
    Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1).map
    (fun z t i => (Real.sqrt 2)⁻¹ * ∑ y, z t y * B i y)

theorem mimoNoisyInterferenceLaw_residual {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    ∃ B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ,
      mimoNoisyInterferenceLaw code H j =
        ((mimoReservedCrossLaw code H j δ).prod (mimoResidualOutputLaw (n := n) B)).map
          (fun z => z.1+z.2) := by
  obtain ⟨B,hB⟩ := mimoNoisyInterferenceLaw_split code H j δ hδ hpsd
  refine ⟨B,?_⟩
  let S := mimoSmoothedCrossLaw code H j δ
  haveI : IsProbabilityMeasure S := by
    dsimp [S, mimoSmoothedCrossLaw]
    have hm : Measurable (fun x : Fin K → Fin n → Fin M → ℂ => fun t =>
      mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => x i t))) := by
      unfold mimoPackCrossInputs
      fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let G := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1))
  let V := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1))
  let f : (Fin n → Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ) → _ :=
    fun z => (fun t i => z t (.inl i), fun t i => z t (.inr i))
  let a : ((Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) → _ :=
    fun z t i => z.1 t i + (1/2 : ℝ) * z.2 t i
  let b : (Fin n → Fin (mimoQuadratureCount N) → ℝ) → _ :=
    fun z t i => (Real.sqrt 2)⁻¹ * ∑ y, z t y * B i y
  have hf : Measurable f := by unfold f; fun_prop
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have hSV : (S.prod V).map (Prod.map id f) = S.prod (G.prod G) := by
    rw [← Measure.map_prod_map S V measurable_id hf, Measure.map_id, mimoOutputNoise_sum_split]
  have hp := Measure.map_prod_map (S.prod G) G ha hb
  have hassoc : ((S.prod G).prod G).map MeasurableEquiv.prodAssoc = S.prod (G.prod G) := Measure.prodAssoc_prod
  have hback : ((S.prod G).prod G) = (S.prod V).map
      (fun z => ((z.1,(f z.2).1),(f z.2).2)) := by
    calc
      _ = (S.prod (G.prod G)).map MeasurableEquiv.prodAssoc.symm := by
        rw [← hassoc, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
      _ = _ := by
        rw [← hSV, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hf)]
        rfl
  rw [hB]
  change (S.prod V).map _ = (((S.prod G).map a).prod (G.map b)).map _
  rw [hp, Measure.map_map (by fun_prop) (ha.prodMap hb), hback,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z t i
  simp [Function.comp_def, Prod.map, f, a, b, Pi.add_apply, add_assoc]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoNoisyInterferenceLaw_residual).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoNoisyInterferenceLaw_residual depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
