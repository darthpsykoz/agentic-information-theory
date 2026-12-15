import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVarianceMoment

/-! Causal factorization of independently Gaussian-smoothed blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

/-- Add independent vector Gaussian noise at every block time. -/
def smoothedBlockJoint {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) (v : ℝ≥0) :
    Measure (Γ × (Fin n → Fin r → ℝ)) :=
  (R.prod (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v))).map
    (fun z => (z.1.1, z.1.2 + z.2))

/-- The latent law retains the noisy prefix and the clean current signal.
Noise at every other time is drawn independently; later coordinates are unused. -/
def latentPastJoint {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) (v : ℝ≥0) (t : Fin n) :
    Measure ((Γ × (Fin t.val → Fin r → ℝ)) × (Fin r → ℝ)) :=
  (R.prod (Measure.pi (fun _ : {i : Fin n // i ≠ t} => vectorGaussian (0 : Fin r → ℝ) v))).map
    (fun z => ((z.1.1, fun i => z.1.2 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hval := congrArg Fin.val h; change i.val = t.val at hval; exact (Nat.ne_of_lt i.isLt) hval⟩), z.1.2 t))

instance smoothedBlockJoint_probability {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) :
    IsProbabilityMeasure (smoothedBlockJoint R v) := by
  unfold smoothedBlockJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun z :
    (Γ × (Fin n → Fin r → ℝ)) × (Fin n → Fin r → ℝ) => (z.1.1,z.1.2+z.2))).aemeasurable).mpr inferInstance

instance latentPastJoint_probability {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R] (v : ℝ≥0) (t : Fin n) :
    IsProbabilityMeasure (latentPastJoint R v t) := by
  unfold latentPastJoint
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

/-- Splitting a product noise law into all coordinates except t and t itself. -/
theorem product_noise_split {n r : ℕ} (v : ℝ≥0) (t : Fin n) :
    (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v)).map
      (fun z => (fun i : {i : Fin n // i ≠ t} => z i, z t)) =
    (Measure.pi (fun _ : {i : Fin n // i ≠ t} => vectorGaussian (0 : Fin r → ℝ) v)).prod
      (vectorGaussian (0 : Fin r → ℝ) v) := by
  let α := fun _ : Fin n => Fin r → ℝ
  let G := vectorGaussian (0 : Fin r → ℝ) v
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (fun i => i ≠ t)
  let z : {i : Fin n // ¬ i ≠ t} := ⟨t,by simp⟩
  let f : (∀ i : {i : Fin n // ¬ i ≠ t}, α i) → (Fin r → ℝ) := fun w => w z
  have hf : Measurable f := measurable_pi_apply z
  have hprod : (Measure.pi (fun _ : {i : Fin n // ¬ i ≠ t} => G)).map f = G := by
    rw [Measure.pi_map_eval]
    simp
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => G) (fun i => i ≠ t)
  have heq : (fun x : Fin n → Fin r → ℝ => (fun i : {i : Fin n // i ≠ t} => x i, x t)) =
      Prod.map id f ∘ e := by rfl
  rw [heq, ← Measure.map_map (measurable_id.prodMap hf) e.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hprod]

/-- The noisy past and noisy current value have the one-step smoothed latent law. -/
theorem smoothedBlockJoint_past_factor {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin n) :
    blockPastJoint (smoothedBlockJoint R v) t = varianceSmoothedJoint (latentPastJoint R v t) v := by
  let G := vectorGaussian (0 : Fin r → ℝ) v
  let N := Measure.pi (fun _ : Fin n => G)
  let V := Measure.pi (fun _ : {i : Fin n // i ≠ t} => G)
  let split : (Fin n → Fin r → ℝ) → (∀ i : {i : Fin n // i ≠ t}, Fin r → ℝ) × (Fin r → ℝ) :=
    fun z => (fun i => z i,z t)
  have hsplit : N.map split = V.prod G := product_noise_split v t
  have hsplitm : Measurable split := by fun_prop
  let join : ((Γ × (Fin n → Fin r → ℝ)) × (Fin n → Fin r → ℝ)) →
      ((Γ × (Fin n → Fin r → ℝ)) × (∀ i : {i : Fin n // i ≠ t}, Fin r → ℝ)) × (Fin r → ℝ) :=
    fun z => ((z.1,(split z.2).1),(split z.2).2)
  have hjoinm : Measurable join := by fun_prop
  have hjoin : (R.prod N).map join = (R.prod V).prod G := by
    have hm := Measure.map_prod_map R N measurable_id hsplitm
    rw [Measure.map_id, hsplit] at hm
    calc
      _ = ((R.prod N).map (Prod.map id split)).map MeasurableEquiv.prodAssoc.symm := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hsplitm)]
        rfl
      _ = _ := by
        rw [← hm, ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]

  let latent : ((Γ × (Fin n → Fin r → ℝ)) × (∀ i : {i : Fin n // i ≠ t}, Fin r → ℝ)) →
      (Γ × (Fin t.val → Fin r → ℝ)) × (Fin r → ℝ) :=
    fun z => ((z.1.1,fun i => z.1.2 ⟨i.val,lt_trans i.isLt t.isLt⟩ +
      z.2 ⟨⟨i.val,lt_trans i.isLt t.isLt⟩, by intro h; have hv := congrArg Fin.val h; change i.val = t.val at hv; exact (Nat.ne_of_lt i.isLt) hv⟩),z.1.2 t)
  have hlam : Measurable latent := by fun_prop
  have hmap : (latentPastJoint R v t).prod G = ((R.prod V).prod G).map (Prod.map latent id) := by
    change ((R.prod V).map latent).prod G = _
    rw [← Measure.map_prod_map (R.prod V) G hlam measurable_id, Measure.map_id]
  unfold blockPastJoint smoothedBlockJoint varianceSmoothedJoint
  rw [hmap, Measure.map_map (by fun_prop) (hlam.prodMap measurable_id),
    Measure.map_map (by fun_prop) (by fun_prop), ← hjoin,
    Measure.map_map (by fun_prop) hjoinm]
  congr 1

/-- The latent clean current signal inherits each finite coordinate moment. -/
theorem latentPastJoint_coordinate_sq_integrable {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (t : Fin n) (i : Fin r)
    (hR : Integrable (fun z => (z.2 t i)^2) R) :
    Integrable (fun z => (z.2 i)^2) (latentPastJoint R v t) := by
  unfold latentPastJoint
  apply (integrable_map_measure (g := fun z : (Γ × (Fin t.val → Fin r → ℝ)) × (Fin r → ℝ) => (z.2 i)^2)
    (by fun_prop) (by fun_prop)).2
  exact hR.comp_fst _

open Lean in
run_cmd do
  for decl in #[``smoothedBlockJoint_probability, ``latentPastJoint_probability, ``product_noise_split, ``smoothedBlockJoint_past_factor, ``latentPastJoint_coordinate_sq_integrable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
