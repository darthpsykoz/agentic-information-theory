import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalNoiseBlockSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectPostprocess

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator
variable {J : Type*} [MeasurableSpace J] {K M m n : ℕ}

/-- Message/complex-input law with independent physical Gaussian smoothing. -/
def directSmoothedInputJoint (R : Measure (J × (Fin n → Fin M → ℂ)))
    (j : Fin K) (δ : ℝ) : Measure (J × (Fin n → Fin M → ℂ)) :=
  (R.prod (Measure.pi fun _ : Fin n => tinNoiseLaw K M)).map
    (fun z => (z.1.1, fun t => z.1.2 t + δ • (fun b =>
      (z.2 t (j,b,false) : ℂ) + (z.2 t (j,b,true) : ℂ)*Complex.I)))

/-- Real-quadrature direct observation with independent output noise of
variance 1/2 per coordinate. -/
def directRealObservation (R : Measure (J × (Fin n → Fin M → ℂ)))
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) : Measure (J × (Fin n → Fin m → ℝ)) :=
  (R.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => gaussianReal 0 (1/2))).map
    (fun z => (z.1.1, fun t => T (z.1.2 t) + z.2 t))

instance directSmoothedInputJoint_probability (R : Measure (J × (Fin n → Fin M → ℂ)))
    [IsProbabilityMeasure R] (j : Fin K) (δ : ℝ) : IsProbabilityMeasure (directSmoothedInputJoint R j δ) := by
  unfold directSmoothedInputJoint
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

/-- The split Gaussian construction is an actual Markov factorization of the
message/direct-output joint law through the smoothed complex input block. -/
theorem directRealObservation_postprocess (R : Measure (J × (Fin n → Fin M → ℂ)))
    [IsProbabilityMeasure R] (j : Fin K) (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      directRealObservation R T = independentPostprocessJoint (directSmoothedInputJoint R j δ)
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => gaussianReal 0 1)
        (fun z x t i => T (x t) i + (Real.sqrt 2)⁻¹ * ∑ a, z t a * B i a) := by
  obtain ⟨B,hB⟩ := physical_noise_split_half_all_blocks j T δ hpsd
  refine ⟨B,?_⟩
  let U := Measure.pi (fun _ : Fin n => tinNoiseLaw K M)
  let V := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1))
  let W := Measure.pi (fun _ : Fin n => (tinNoiseLaw K M).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1)))
  let split : (Fin n → (TinNoiseIndex K M → ℝ) × (Fin m → ℝ)) →
      (Fin n → TinNoiseIndex K M → ℝ) × (Fin n → Fin m → ℝ) := fun z => (fun t => (z t).1, fun t => (z t).2)
  have hsplit : W.map split = U.prod V :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin n => tinNoiseLaw K M)
      (fun _ : Fin n => Measure.pi fun _ : Fin m => gaussianReal 0 1)).map_eq
  have hsplitm : Measurable split := by fun_prop
  let join : ((J × (Fin n → Fin M → ℂ)) × (Fin n → (TinNoiseIndex K M → ℝ) × (Fin m → ℝ))) →
      ((J × (Fin n → Fin M → ℂ)) × (Fin n → TinNoiseIndex K M → ℝ)) × (Fin n → Fin m → ℝ) :=
    fun z => ((z.1,(split z.2).1),(split z.2).2)
  have hjoinm : Measurable join := by fun_prop
  have hjoin : (R.prod W).map join = (R.prod U).prod V := by
    have hm := Measure.map_prod_map R W measurable_id hsplitm
    rw [Measure.map_id, hsplit] at hm
    calc
      _ = ((R.prod W).map (Prod.map id split)).map MeasurableEquiv.prodAssoc.symm := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hsplitm)]
        rfl
      _ = _ := by
        rw [← hm, ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
  let noise : (Fin n → (TinNoiseIndex K M → ℝ) × (Fin m → ℝ)) → Fin n → Fin m → ℝ :=
    fun z t i => δ * T (fun b => ((z t).1 (j,b,false) : ℂ) + ((z t).1 (j,b,true) : ℂ)*Complex.I) i +
      (Real.sqrt 2)⁻¹ * ∑ a, (z t).2 a * B i a
  have hnoise : Measurable noise := by unfold noise; fun_prop
  have hn : W.map noise = Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin m => gaussianReal 0 (1/2)) := hB n
  have hp := Measure.map_prod_map R W measurable_id hnoise
  rw [Measure.map_id, hn] at hp
  have hobs : directRealObservation R T = (R.prod W).map
      (fun z => (z.1.1, fun t => T (z.1.2 t) + noise z.2 t)) := by
    unfold directRealObservation
    rw [hp, Measure.map_map (by fun_prop) (measurable_id.prodMap hnoise)]
    rfl
  let sm : ((J × (Fin n → Fin M → ℂ)) × (Fin n → TinNoiseIndex K M → ℝ)) → J × (Fin n → Fin M → ℂ) :=
    fun z => (z.1.1,fun t => z.1.2 t + δ • (fun b =>
      (z.2 t (j,b,false) : ℂ) + (z.2 t (j,b,true) : ℂ)*Complex.I))
  have hsm : Measurable sm := by unfold sm; fun_prop
  have hpost : independentPostprocessJoint (directSmoothedInputJoint R j δ) V
      (fun z x t i => T (x t) i + (Real.sqrt 2)⁻¹ * ∑ a, z t a * B i a) =
      ((R.prod U).prod V).map (fun z => (z.1.1.1, fun t i => T (z.1.1.2 t + δ • (fun b =>
        (z.1.2 t (j,b,false) : ℂ) + (z.1.2 t (j,b,true) : ℂ)*Complex.I)) i +
        (Real.sqrt 2)⁻¹ * ∑ a, z.2 t a * B i a)) := by
    unfold independentPostprocessJoint directSmoothedInputJoint
    change (((R.prod U).map sm).prod V).map _ = _
    have hp' : ((R.prod U).map sm).prod V = ((R.prod U).prod V).map (Prod.map sm id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (R.prod U) V hsm measurable_id
    rw [hp', Measure.map_map (by fun_prop) (hsm.prodMap measurable_id)]
    rfl
  rw [hobs,hpost, ← hjoin, Measure.map_map (by fun_prop) hjoinm]
  congr 1
  funext z
  ext t i
  · rfl
  · simp [join,split,noise,sm,map_add,map_smul,smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    ring

/-- The direct observation contains no more message information than the
Gaussian-smoothed complex input. -/
theorem directRealObservation_information_le (R : Measure (J × (Fin n → Fin M → ℂ)))
    [IsProbabilityMeasure R] (j : Fin K) (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ) :
    jointMutualInformation (directRealObservation R T) ≤ jointMutualInformation (directSmoothedInputJoint R j δ) := by
  obtain ⟨B,hB⟩ := directRealObservation_postprocess R j T δ hpsd
  rw [hB]
  apply independentPostprocessJoint_information_le
  fun_prop

open Lean in
run_cmd do
  for decl in #[``directSmoothedInputJoint_probability, ``directRealObservation_postprocess,
      ``directRealObservation_information_le] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
