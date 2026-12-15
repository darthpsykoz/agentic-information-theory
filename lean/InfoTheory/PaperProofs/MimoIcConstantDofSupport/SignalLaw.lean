import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory

 theorem quantizationGaussianJoint_add_signal {X : Type*} [MeasurableSpace X] {n : ℕ}
    (g : X → Fin n → ℝ) (hg : Measurable g)
    (μ : Measure X) (ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (scale : ℝ) :
    ((quantizationGaussianJoint scale ν).prod μ).map
      (fun t => (g t.2 + t.1.1, fun i => scale * g t.2 i + t.1.2 i)) =
    quantizationGaussianJoint scale ((μ.prod ν).map (fun t => g t.1 + t.2)) := by
  let γ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let obs : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun t => (t.1, fun i => scale * t.1 i + t.2 i)
  let sig : X × (Fin n → ℝ) → (Fin n → ℝ) := fun t => g t.1 + t.2
  let out : ((Fin n → ℝ) × (Fin n → ℝ)) × X → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun t => (g t.2 + t.1.1, fun i => scale * g t.2 i + t.1.2 i)
  have hobs : Measurable obs := by dsimp [obs]; fun_prop
  have hsig : Measurable sig := by dsimp [sig]; fun_prop
  have hout : Measurable out := by dsimp [out]; fun_prop
  change ((Measure.map obs (ν.prod γ)).prod μ).map out =
    ((Measure.map sig (μ.prod ν)).prod γ).map obs
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := γ),
    Measure.map_prod_map _ _ hobs measurable_id,
    Measure.map_prod_map _ _ hsig measurable_id]
  rw [Measure.map_map hout (hobs.prodMap measurable_id),
    Measure.map_map hobs (hsig.prodMap measurable_id)]
  simp only [Measure.map_id]
  have hswap : (ν.prod γ).prod μ = (μ.prod (ν.prod γ)).map Prod.swap := by
    exact Measure.prod_swap.symm
  rw [hswap, ← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := γ)]
  rw [Measure.map_map (hout.comp (hobs.prodMap measurable_id)) measurable_swap]
  rw [Measure.map_map ((hout.comp (hobs.prodMap measurable_id)).comp measurable_swap)
    MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext t
  rcases t with ⟨⟨x, v⟩, z⟩
  change (g x + v, fun i => scale * g x i + (scale * v i + z i)) =
    (g x + v, fun i => scale * (g x + v) i + z i)
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

open Lean in
run_cmd do
  for decl in #[``quantizationGaussianJoint_add_signal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
