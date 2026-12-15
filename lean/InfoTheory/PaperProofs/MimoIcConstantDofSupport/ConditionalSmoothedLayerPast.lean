import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000
variable {Γ : Type*} [MeasurableSpace Γ] {L n : ℕ} (r : ℕ → ℕ)

def conditionalSmoothedLayerJoint
    (R : Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i))) (v : ℝ≥0) :
    Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i)) :=
  (R.prod (layerNoise r v)).map (fun z => (z.1.1,fun i => z.1.2 i + z.2 i))

def conditionalLayerLatentPast
    (R : Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i))) (v : ℝ≥0) (t : Fin L) :
    Measure ((Γ × (∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ)) × layerBlock (n := n) r t) :=
  (R.prod (Measure.pi (fun i : {i : Fin L // i ≠ t} =>
    Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val.val) → ℝ) v))).map
    (fun z => ((z.1.1,fun i => z.1.2 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hv := congrArg Fin.val h; change i.val = t.val at hv; exact (Nat.ne_of_lt i.isLt) hv⟩),z.1.2 t))

instance conditionalSmoothedLayerJoint_probability
    (R : Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i))) [IsProbabilityMeasure R] (v : ℝ≥0) :
    IsProbabilityMeasure (conditionalSmoothedLayerJoint r R v) := by
  unfold conditionalSmoothedLayerJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance conditionalLayerLatentPast_probability
    (R : Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i))) [IsProbabilityMeasure R] (v : ℝ≥0) (t : Fin L) :
    IsProbabilityMeasure (conditionalLayerLatentPast r R v t) := by
  unfold conditionalLayerLatentPast
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Conditional on a retained variable and the noisy earlier layers, the
current layer is still independently Gaussian-smoothed. -/
theorem conditionalSmoothedLayerJoint_past_factor
    (R : Measure (Γ × (∀ i : Fin L, layerBlock (n := n) r i))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin L) :
    dependentLayerPastJoint (E := fun a => Fin n → Fin (r a) → ℝ)
      (conditionalSmoothedLayerJoint r R v) t = smoothedBlockJoint (conditionalLayerLatentPast r R v t) v := by
  let α : Fin L → Type := fun i => layerBlock (n := n) r i
  let G : ∀ i, Measure (α i) := fun i => Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val) → ℝ) v
  let N := Measure.pi G
  let V := Measure.pi (fun i : {i : Fin L // i ≠ t} => G i)
  let split : (∀ i, α i) → (∀ i : {i : Fin L // i ≠ t}, α i) × α t :=
    fun z => (fun i => z i,z t)
  have hsplit : N.map split = V.prod (G t) := layerNoise_split r v t
  have hsplitm : Measurable split := by fun_prop
  let join : ((Γ × (∀ i, α i)) × (∀ i, α i)) → (((Γ × (∀ i, α i)) × (∀ i : {i : Fin L // i ≠ t}, α i)) × α t) :=
    fun z => ((z.1,(split z.2).1),(split z.2).2)
  have hjoinm : Measurable join := by fun_prop
  have hjoin : (R.prod N).map join = (R.prod V).prod (G t) := by
    have hm := Measure.map_prod_map R N measurable_id hsplitm
    rw [Measure.map_id, hsplit] at hm
    calc
      _ = ((R.prod N).map (Prod.map id split)).map MeasurableEquiv.prodAssoc.symm := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hsplitm)]
        rfl
      _ = _ := by
        rw [← hm, ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
  let latent : ((Γ × (∀ i, α i)) × (∀ i : {i : Fin L // i ≠ t}, α i)) →
      ((Γ × (∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ)) × α t) :=
    fun z => ((z.1.1,fun i => z.1.2 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hv := congrArg Fin.val h; change i.val = t.val at hv; exact (Nat.ne_of_lt i.isLt) hv⟩),z.1.2 t)
  have hlam : Measurable latent := by fun_prop
  have hmap : (conditionalLayerLatentPast r R v t).prod (G t) = ((R.prod V).prod (G t)).map (Prod.map latent id) := by
    change ((R.prod V).map latent).prod (G t) = _
    rw [← Measure.map_prod_map (R.prod V) (G t) hlam measurable_id, Measure.map_id]
  unfold dependentLayerPastJoint conditionalSmoothedLayerJoint smoothedBlockJoint
  rw [hmap, Measure.map_map (by fun_prop) (hlam.prodMap measurable_id),
    Measure.map_map (by fun_prop) (by fun_prop), ← hjoin,
    Measure.map_map (by fun_prop) hjoinm]
  congr 1

open Lean in
run_cmd do
  for decl in #[``conditionalSmoothedLayerJoint_probability, ``conditionalLayerLatentPast_probability,
      ``conditionalSmoothedLayerJoint_past_factor] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
