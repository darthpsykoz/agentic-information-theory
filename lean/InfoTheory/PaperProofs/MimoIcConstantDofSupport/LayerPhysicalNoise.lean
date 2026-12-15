import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeGaussian

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- Real frame coordinates grouped by layer and flattened within each layer. -/
def layerFrameCoordinate {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (x : Fin M → ℂ)
    (i : Fin L) (a : Fin (u i.val * 2)) : ℝ :=
  realFrame (fun z => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm z)) x
    (layerQuadratureEquiv u L (layerFlatIndexEquiv u L ⟨i,a⟩))

def layerNoiseExtraction {u : ℕ → ℕ} {L K M : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ε : ℝ) (z : TinNoiseIndex K M → ℝ) :
    ∀ i : Fin L, Fin (u i.val * 2) → ℝ :=
  fun i a => Real.sqrt ε * layerFrameCoordinate Φ
    (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) i a

/-- All layer coordinates of a single time's physical Gaussian noise are
independent, with real variance ε/2. -/
theorem layerNoiseExtraction_law {u : ℕ → ℕ} {L K M : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (tinNoiseLaw K M).map (layerNoiseExtraction j Φ ε) =
      Measure.pi (fun i : Fin L => vectorGaussian (0 : Fin (u i.val * 2) → ℝ) ⟨ε/2, by positivity⟩) := by
  let f : (TinNoiseIndex K M → ℝ) → (layerFrameIndex u L × Fin 2 → ℝ) :=
    fun z q => Real.sqrt ε * realFrame (fun a => Φ ((Fintype.equivFin (layerFrameIndex u L)).symm a))
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) (layerQuadratureEquiv u L q)
  let g : (layerFrameIndex u L × Fin 2 → ℝ) → (∀ i : Fin L, Fin (u i.val * 2) → ℝ) :=
    fun x i a => x (layerFlatIndexEquiv u L ⟨i,a⟩)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (tinNoiseLaw K M).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, show (tinNoiseLaw K M).map f = _ from layerFrameGaussian_scaled j Φ hΦ ε hε]
  exact layerGaussian_reindex ⟨ε/2, by positivity⟩

/-- Independent physical noise at each time gives the exact unequal-layer
product noise law used by `smoothedLayerLaw`. -/
theorem layerNoiseExtraction_block_law {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Φ : layerFrameIndex u L → Fin M → ℂ)
    (hΦ : ∀ a b, ∑ x, star (Φ a x) * Φ b x = if a = b then (1 : ℂ) else 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin n => tinNoiseLaw K M)).map
      (fun z i t a => layerNoiseExtraction j Φ ε (z t) i a) =
      layerNoise (n := n) (fun i => u i * 2) ⟨ε/2, by positivity⟩ := by
  let f := layerNoiseExtraction j Φ ε
  have hf : Measurable f := by unfold f layerNoiseExtraction layerFrameCoordinate; fun_prop
  let swap := fun (z : Fin n → (∀ i : Fin L, Fin (u i.val * 2) → ℝ)) i t => z t i
  have hs : Measurable swap := by unfold swap; fun_prop
  change (Measure.pi (fun _ : Fin n => tinNoiseLaw K M)).map (swap ∘ fun z t => f (z t)) = _
  rw [← Measure.map_map hs (by fun_prop), Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  have hlaw : (tinNoiseLaw K M).map f = Measure.pi (fun i : Fin L =>
      vectorGaussian (0 : Fin (u i.val * 2) → ℝ) (⟨ε/2, by positivity⟩ : ℝ≥0)) :=
    layerNoiseExtraction_law j Φ hΦ ε hε
  rw [hlaw]
  exact layerTimeGaussian_swap (fun i => u i * 2) ⟨ε/2, by positivity⟩

open Lean in
run_cmd do
  for decl in #[``layerNoiseExtraction_law, ``layerNoiseExtraction_block_law] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
