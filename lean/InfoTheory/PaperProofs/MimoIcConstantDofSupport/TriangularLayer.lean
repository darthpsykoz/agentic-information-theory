import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockReceiver
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChain
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

abbrev LayerBlocks (r : ℕ → ℕ) (m n : ℕ) := ∀ i : Fin n, Fin m → Fin (r i.val) → ℝ

abbrev layerPrefix {m n : ℕ} (r : ℕ → ℕ) (t : Fin n) := LayerBlocks r m t.val

def layerRestriction {m n : ℕ} {r : ℕ → ℕ} (t : Fin n) (x : LayerBlocks r m n) : layerPrefix (m := m) r t :=
  fun q => x ⟨q.val,lt_trans q.isLt t.isLt⟩

def userLayerPairJoint {m n : ℕ} {r : ℕ → ℕ}
    (μ : Measure (LayerBlocks r m n)) (t : Fin n) :
    Measure (layerPrefix (m := m) r t × (Fin m → Fin (r t.val) → ℝ)) :=
  μ.map (fun x => (layerRestriction t x,x t))

def triangularOutput {k m n : ℕ} (r s : ℕ → ℕ)
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (x : Fin k → LayerBlocks r m n) : LayerBlocks s m n :=
  fun t u => A t (fun i => x i t u) + b t (fun i => layerRestriction t (x i)) u

def triangularPrefix {k m n : ℕ} (r s : ℕ → ℕ) (t : Fin n)
    (A : ∀ q : Fin n, (Fin k → Fin (r q.val) → ℝ) →ₗ[ℝ] (Fin (s q.val) → ℝ))
    (b : ∀ q : Fin n, (Fin k → layerPrefix (m := m) r q) → Fin m → Fin (s q.val) → ℝ)
    (x : Fin k → layerPrefix (m := m) r t) : layerPrefix (m := m) s t :=
  fun q u => A ⟨q.val,lt_trans q.isLt t.isLt⟩ (fun i => x i q u) +
    b ⟨q.val,lt_trans q.isLt t.isLt⟩ (fun i p => x i ⟨p.val,lt_trans p.isLt q.isLt⟩) u

def triangularReceiverJoint {k m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n))
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ) :
    Measure (Unit × LayerBlocks s m n) :=
  (Measure.pi μ).map (fun x => ((),triangularOutput r s A b x))

theorem triangularReceiver_past_eq {k m n : ℕ} (r s : ℕ → ℕ)
    (μ : Fin k → Measure (LayerBlocks r m n)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : ∀ t : Fin n, (Fin k → Fin (r t.val) → ℝ) →ₗ[ℝ] (Fin (s t.val) → ℝ))
    (b : ∀ t : Fin n, (Fin k → layerPrefix (m := m) r t) → Fin m → Fin (s t.val) → ℝ)
    (hb : ∀ t, Measurable (b t)) (t : Fin n) :
    dependentLayerPastJoint (E := fun a => Fin m → Fin (s a) → ℝ) (triangularReceiverJoint r s μ A b) t =
      receiverBlockJoint (fun i => userLayerPairJoint (μ i) t) (A t) (b t)
        (fun x => ((),triangularPrefix r s t A b x)) := by
  have hA (q : Fin n) : Measurable (A q) := (A q).continuous_of_finiteDimensional.measurable
  have hrestrict : Measurable (layerRestriction (r := r) (m := m) t) := by unfold layerRestriction; fun_prop
  have hout : Measurable (triangularOutput r s A b) := by
    unfold triangularOutput layerRestriction
    fun_prop
  have hpair : Measurable (fun x : LayerBlocks r m n => (layerRestriction t x,x t)) := by fun_prop
  have hpi : Measure.pi (fun i => userLayerPairJoint (μ i) t) =
      (Measure.pi μ).map (fun x i => (layerRestriction t (x i), x i t)) := by
    unfold userLayerPairJoint
    exact (Measure.pi_map_pi (fun _ => hpair.aemeasurable)).symm
  unfold dependentLayerPastJoint triangularReceiverJoint receiverBlockJoint
  rw [Measure.map_map (by fun_prop) (measurable_const.prodMk hout), hpi,
    Measure.map_map (by unfold triangularPrefix; fun_prop) (by fun_prop)]
  congr 1

open Lean in
run_cmd do
  for decl in #[``triangularReceiver_past_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
