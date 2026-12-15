import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChain

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
variable {L n : ℕ} (r : ℕ → ℕ)

abbrev layerBlock (i : Fin L) := Fin n → Fin (r i.val) → ℝ

def layerNoise (v : ℝ≥0) : Measure (∀ i : Fin L, layerBlock (n := n) r i) :=
  Measure.pi fun i => Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val) → ℝ) v

instance layerNoise_probability (v : ℝ≥0) : IsProbabilityMeasure (layerNoise (L := L) (n := n) r v) := by
  unfold layerNoise
  infer_instance

def smoothedLayerLaw (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i)) (v : ℝ≥0) :
    Measure (∀ i : Fin L, layerBlock (n := n) r i) :=
  (μ.prod (layerNoise r v)).map (fun z i => z.1 i + z.2 i)

def layerPastJoint (P : Measure (∀ i : Fin L, layerBlock (n := n) r i)) (t : Fin L) :
    Measure ((∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ) × layerBlock (n := n) r t) :=
  P.map (fun z => (fun i => z ⟨i.val,lt_trans i.isLt t.isLt⟩, z t))

def layerLatentPast (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i)) (v : ℝ≥0) (t : Fin L) :
    Measure ((∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ) × layerBlock (n := n) r t) :=
  (μ.prod (Measure.pi (fun i : {i : Fin L // i ≠ t} =>
    Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val.val) → ℝ) v))).map
    (fun z => (fun i => z.1 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hv := congrArg Fin.val h; change i.val = t.val at hv; exact (Nat.ne_of_lt i.isLt) hv⟩,
      z.1 t))

instance smoothedLayerLaw_probability (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i))
    [IsProbabilityMeasure μ] (v : ℝ≥0) : IsProbabilityMeasure (smoothedLayerLaw r μ v) := by
  unfold smoothedLayerLaw
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

instance layerLatentPast_probability (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i))
    [IsProbabilityMeasure μ] (v : ℝ≥0) (t : Fin L) : IsProbabilityMeasure (layerLatentPast r μ v t) := by
  unfold layerLatentPast
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

/-- Split the independent, width-dependent layer noise into current and other layers. -/
theorem layerNoise_split (v : ℝ≥0) (t : Fin L) :
    (layerNoise (n := n) r v).map (fun z => (fun i : {i : Fin L // i ≠ t} => z i, z t)) =
      (Measure.pi (fun i : {i : Fin L // i ≠ t} =>
        Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val.val) → ℝ) v)).prod
      (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r t.val) → ℝ) v) := by
  let α : Fin L → Type := fun i => layerBlock (n := n) r i
  let G : ∀ i, Measure (α i) := fun i => Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val) → ℝ) v
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (fun i => i ≠ t)
  let z : {i : Fin L // ¬ i ≠ t} := ⟨t,by simp⟩
  let f : (∀ i : {i : Fin L // ¬ i ≠ t}, α i) → α t := fun w => w z
  have hf : Measurable f := measurable_pi_apply z
  have hprod : (Measure.pi (fun i : {i : Fin L // ¬ i ≠ t} => G i)).map f = G t := by
    rw [Measure.pi_map_eval]
    simp
    rfl
  have he := measurePreserving_piEquivPiSubtypeProd G (fun i => i ≠ t)
  have heq : (fun x : ∀ i, α i => (fun i : {i : Fin L // i ≠ t} => x i, x t)) =
      Prod.map id f ∘ e := by rfl
  change (Measure.pi G).map _ = _
  rw [heq, ← Measure.map_map (measurable_id.prodMap hf) e.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hprod]

/-- The noisy higher-layer prefix and noisy current layer have the block
smoothing law of the corresponding latent prefix/current pair. -/
theorem smoothedLayerLaw_past_factor (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i))
    [IsProbabilityMeasure μ] (v : ℝ≥0) (t : Fin L) :
    layerPastJoint r (smoothedLayerLaw r μ v) t = smoothedBlockJoint (layerLatentPast r μ v t) v := by
  let α : Fin L → Type := fun i => layerBlock (n := n) r i
  let G : ∀ i, Measure (α i) := fun i => Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (r i.val) → ℝ) v
  let N := Measure.pi G
  let V := Measure.pi (fun i : {i : Fin L // i ≠ t} => G i)
  let split : (∀ i, α i) → (∀ i : {i : Fin L // i ≠ t}, α i) × α t :=
    fun z => (fun i => z i,z t)
  have hsplit : N.map split = V.prod (G t) := layerNoise_split r v t
  have hsplitm : Measurable split := by fun_prop
  let join : ((∀ i, α i) × (∀ i, α i)) → (((∀ i, α i) × (∀ i : {i : Fin L // i ≠ t}, α i)) × α t) :=
    fun z => ((z.1,(split z.2).1),(split z.2).2)
  have hjoinm : Measurable join := by fun_prop
  have hjoin : (μ.prod N).map join = (μ.prod V).prod (G t) := by
    have hm := Measure.map_prod_map μ N measurable_id hsplitm
    rw [Measure.map_id, hsplit] at hm
    calc
      _ = ((μ.prod N).map (Prod.map id split)).map MeasurableEquiv.prodAssoc.symm := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hsplitm)]
        rfl
      _ = _ := by
        rw [← hm, ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
  let latent : ((∀ i, α i) × (∀ i : {i : Fin L // i ≠ t}, α i)) →
      ((∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ) × α t) :=
    fun z => (fun i => z.1 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hv := congrArg Fin.val h; change i.val = t.val at hv; exact (Nat.ne_of_lt i.isLt) hv⟩,z.1 t)
  have hlam : Measurable latent := by fun_prop
  have hmap : (layerLatentPast r μ v t).prod (G t) = ((μ.prod V).prod (G t)).map (Prod.map latent id) := by
    change ((μ.prod V).map latent).prod (G t) = _
    rw [← Measure.map_prod_map (μ.prod V) (G t) hlam measurable_id, Measure.map_id]
  unfold layerPastJoint smoothedLayerLaw smoothedBlockJoint
  rw [hmap, Measure.map_map (by fun_prop) (hlam.prodMap measurable_id),
    Measure.map_map (by fun_prop) (by fun_prop), ← hjoin,
    Measure.map_map (by fun_prop) hjoinm]
  congr 1

/-- The latent clean current block inherits every coordinate second moment. -/
theorem layerLatentPast_coordinate_sq_integrable
    (μ : Measure (∀ i : Fin L, layerBlock (n := n) r i)) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (t : Fin L) (a : Fin n) (j : Fin (r t.val))
    (hμ : Integrable (fun z => (z t a j)^2) μ) :
    Integrable (fun z => (z.2 a j)^2) (layerLatentPast r μ v t) := by
  unfold layerLatentPast
  apply (integrable_map_measure (g := fun z : (∀ i : Fin t.val, Fin n → Fin (r i.val) → ℝ) × layerBlock (n := n) r t => (z.2 a j)^2)
    (by fun_prop) (by fun_prop)).2
  exact hμ.comp_fst _

open Lean in
run_cmd do
  for decl in #[``smoothedLayerLaw_probability, ``layerLatentPast_probability, ``layerNoise_split,
      ``smoothedLayerLaw_past_factor, ``layerLatentPast_coordinate_sq_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
