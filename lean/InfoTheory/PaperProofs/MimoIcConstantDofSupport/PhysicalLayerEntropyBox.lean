import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerBlockEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerEntropyUpper
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

def physicalCleanLayerLaw {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ)) :
    Measure (LayerBlocks (fun i => u i*2) n L) := ν.map (layerCleanCoordinates Φ)

instance physicalCleanLayerLaw_probability {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (physicalCleanLayerLaw Φ ν) := by
  unfold physicalCleanLayerLaw
  have hc : Measurable (layerCleanCoordinates (n := n) Φ) := by unfold layerCleanCoordinates layerFrameCoordinate; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance

def physicalLayerUpperConstant {u : ℕ → ℕ} {L M : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (v : ℝ≥0) (t : Fin L) : ℝ :=
  |(u t.val : ℝ)*Real.log (1+physicalLayerEnergyFactor Φ t) +
    (u t.val : ℝ)*Real.log (2*Real.pi) + 1 + ((u t.val*2 : ℕ) : ℝ)*(v : ℝ)|

/-- The actual conditional input-layer entropy obeys n[u log P + C]. -/
theorem physical_input_layer_entropy_upper {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ))
    [IsProbabilityMeasure ν] (v : ℝ≥0) (hv : v ≠ 0)
    (power : ℝ) (hp : 1 ≤ power)
    (hmom : ∀ t b, Integrable (fun x => ‖x t b‖^2) ν)
    (henergy : (∫ x, ∑ t : Fin n, ∑ b : Fin M, ‖x t b‖^2 ∂ν) ≤ (n : ℝ)*power)
    (t : Fin L) :
    triangularInputLayerEntropy (fun i => u i*2) (smoothedLayerLaw (fun i => u i*2)
      (physicalCleanLayerLaw Φ ν) v) t ≤
      (n : ℝ) * ((u t.val : ℝ)*Real.log power + physicalLayerUpperConstant Φ v t) := by
  let B := 1+physicalLayerEnergyFactor Φ t
  have hB : 1 ≤ B := by dsimp [B]; linarith [physicalLayerEnergyFactor_nonneg Φ t]
  have hBpos : 0 < B := by linarith
  have hpow : 1 ≤ B*power := by nlinarith
  have hμmom (a : Fin n) (b : Fin (u t.val*2)) : Integrable (fun x => (x t a b)^2) (physicalCleanLayerLaw Φ ν) := by
    unfold physicalCleanLayerLaw
    apply (integrable_map_measure (show AEStronglyMeasurable
      (fun x : LayerBlocks (fun i => u i*2) n L => (x t a b)^2) _ from
        (show Measurable (fun x : LayerBlocks (fun i => u i*2) n L => (x t a b)^2) by fun_prop).aestronglyMeasurable)
      ((show Measurable (layerCleanCoordinates (n := n) Φ) by unfold layerCleanCoordinates layerFrameCoordinate; fun_prop).aemeasurable)).mpr
    exact layerCleanCoordinates_sq_integrable Φ ν hmom t a b
  have hμenergy : (∫ x, ∑ a : Fin n, ∑ b : Fin (u t.val*2), (x t a b)^2 ∂physicalCleanLayerLaw Φ ν) ≤
      (n : ℝ)*(B*power) := by
    have hh := layerCleanCoordinates_energy_le Φ ν hmom power henergy t
    change (∫ x, ∑ a : Fin n, ∑ b : Fin (u t.val*2), (x t a b)^2 ∂physicalCleanLayerLaw Φ ν) ≤ _ at hh
    have hn : (0 : ℝ) ≤ n := by positivity
    have hp0 : 0 ≤ power := by linarith
    dsimp [B]
    nlinarith
  have hh := triangular_input_entropy_upper (fun i => u i*2) (physicalCleanLayerLaw Φ ν) v hv
    (B*power) hpow t hμmom hμenergy
  rw [Real.log_mul (by linarith : B ≠ 0) (by linarith : power ≠ 0)] at hh
  have habs := le_abs_self ((u t.val : ℝ)*Real.log B +
    (u t.val : ℝ)*Real.log (2*Real.pi)+1+((u t.val*2 : ℕ) : ℝ)*(v : ℝ))
  have hn : (0 : ℝ) ≤ n := by positivity
  unfold physicalLayerUpperConstant
  change _ ≤ (n : ℝ)*((u t.val : ℝ)*Real.log power + |(u t.val : ℝ)*Real.log B +
    (u t.val : ℝ)*Real.log (2*Real.pi)+1+((u t.val*2 : ℕ) : ℝ)*(v : ℝ)|)
  push_cast at hh habs ⊢
  nlinarith [mul_nonneg hn (sub_nonneg.mpr habs)]

/-- The lower box needs only finite coordinate moments and positive smoothing. -/
theorem physical_input_layer_entropy_lower {u : ℕ → ℕ} {L M n : ℕ}
    (Φ : layerFrameIndex u L → Fin M → ℂ) (ν : Measure (Fin n → Fin M → ℂ))
    [IsProbabilityMeasure ν] (v : ℝ≥0) (hv : v ≠ 0)
    (hmom : ∀ t b, Integrable (fun x => ‖x t b‖^2) ν) (t : Fin L) :
    -(n : ℝ)*layerEntropyLowerConstant (u t.val*2) v ≤
      triangularInputLayerEntropy (fun i => u i*2)
        (smoothedLayerLaw (fun i => u i*2) (physicalCleanLayerLaw Φ ν) v) t := by
  have hm : ∀ a b, Integrable (fun x : LayerBlocks (fun i => u i*2) n L => (x t a b)^2) (physicalCleanLayerLaw Φ ν) := by
   intro a b
   unfold physicalCleanLayerLaw
   apply (integrable_map_measure (show AEStronglyMeasurable
    (fun x : LayerBlocks (fun i => u i*2) n L => (x t a b)^2) _ from
      (show Measurable (fun x : LayerBlocks (fun i => u i*2) n L => (x t a b)^2) by fun_prop).aestronglyMeasurable)
    ((show Measurable (layerCleanCoordinates (n := n) Φ) by unfold layerCleanCoordinates layerFrameCoordinate; fun_prop).aemeasurable)).mpr
   exact layerCleanCoordinates_sq_integrable Φ ν hmom t a b
  exact triangular_input_entropy_lower (fun i => u i*2) (physicalCleanLayerLaw Φ ν) v hv t hm

open Lean in
run_cmd do
  for decl in #[``physical_input_layer_entropy_upper, ``physical_input_layer_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
