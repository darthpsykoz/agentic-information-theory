import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinEnsemble
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AdditiveObservation

/-! Receiver projection and rescaling of the joint law used in treating
interference as noise. The input variable is the unscaled antenna vector. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory InformationTheory

variable {K M N n : ℕ}

/-- Applying measurable functions separately to the two observations
can only decrease their mutual information. -/
theorem jointMutualInformation_map_le {X Y A B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {f : X → A} {g : Y → B} (hf : Measurable f) (hg : Measurable g) :
    jointMutualInformation (P.map (Prod.map f g)) ≤ jointMutualInformation P := by
  have hd := klDiv_map_le P ((P.map Prod.fst).prod (P.map Prod.snd)) (hf.prodMap hg)
  rw [← Measure.map_prod_map _ _ hf hg,
    Measure.map_map hf measurable_fst, Measure.map_map hg measurable_snd] at hd
  unfold jointMutualInformation
  rw [Measure.map_map measurable_fst (hf.prodMap hg), Measure.map_map measurable_snd (hf.prodMap hg)]
  exact hd

def scaledInputs (μ : Fin K → Measure (Fin M → ℂ)) (a : ℝ) (i : Fin K) :=
  (μ i).map (fun x => a • x)

instance scaledInputs_prob (μ : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ℝ) (i : Fin K) : IsProbabilityMeasure (scaledInputs μ a i) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun x : Fin M → ℂ => a • x) by fun_prop).aemeasurable).mpr inferInstance

variable (H : ConstantMimoChannel K M N) (j : Fin K)
  (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ))

def projectedDirect (x : Fin M → ℂ) : Fin n → ℝ :=
  T (fun b => ∑ i, H (j,j,b,i) * x i)

@[fun_prop]
theorem measurable_projectedDirect : Measurable (projectedDirect H j T) :=
  T.continuous_of_finiteDimensional.measurable.comp
    (show Measurable (fun (x : Fin M → ℂ) b => ∑ i, H (j,j,b,i) * x i) by fun_prop)

def projectedCross (x : {i : Fin K // i ≠ j} → Fin M → ℂ) : Fin n → ℝ :=
  T (fun b => ∑ i : {i : Fin K // i ≠ j}, ∑ k, H (j,i.val,b,k) * x i k)

@[fun_prop]
theorem measurable_projectedCross : Measurable (projectedCross H j T) := by
  unfold projectedCross
  apply T.continuous_of_finiteDimensional.measurable.comp
  fun_prop

variable (μ : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Unscaled projected interference from all users except the intended user. -/
def projectedCrossLaw : Measure (Fin n → ℝ) :=
  (Measure.pi fun i : {i : Fin K // i ≠ j} => μ i.val).map (projectedCross H j T)

instance projectedCrossLaw_prob : IsProbabilityMeasure (projectedCrossLaw H j T μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_projectedCross H j T).aemeasurable).mpr inferInstance

private theorem projectedInput_pair :
    MeasurePreserving (fun x : Fin K → Fin M → ℂ =>
        (x j, projectedCross H j T (fun i => x i.val))) (Measure.pi μ)
      ((μ j).prod (projectedCrossLaw H j T μ)) := by
  let ν := Measure.pi fun i : {i : Fin K // i ≠ j} => μ i.val
  have hc : MeasurePreserving (projectedCross H j T) ν (projectedCrossLaw H j T μ) :=
    ⟨measurable_projectedCross H j T, rfl⟩
  exact ((MeasurePreserving.id (μ j)).prod hc).comp
    (independent_select_extra μ (fun i : {i : Fin K // i ≠ j} => i.val)
      Subtype.val_injective j (fun i => Ne.symm i.property))

private theorem projectedOutput_eq (a : ℝ) (x : Fin K → Fin M → ℂ)
    (z : TinNoiseIndex K N → ℝ) :
    Real.sqrt 2 • T (tinOutput H j (fun i => a • x i, z)) =
      (Real.sqrt 2 * a) • projectedDirect H j T (x j) +
        ((Real.sqrt 2 * a) • projectedCross H j T (fun i => x i.val) +
          Real.sqrt 2 • T (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) := by
  have hs : tinOutput H j (fun i => a • x i, z) =
      a • ((fun b => ∑ k, H (j,j,b,k) * x j k) +
        (fun b => ∑ i : {i : Fin K // i ≠ j}, ∑ k, H (j,i.val,b,k) * x i.val k)) +
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) := by
    funext b
    simp only [tinOutput, Pi.smul_apply, Pi.add_apply, mul_smul_comm, ← Finset.smul_sum]
    have he (f : Fin K → ℂ) : ∑ i, f i = f j + ∑ i : {i : Fin K // i ≠ j}, f i.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_subtype _ (p := fun i => i ≠ j) (by simp)]
    rw [he]
  rw [hs, map_add, map_smul, map_add, smul_add, smul_smul, smul_add, add_assoc]
  rfl

private theorem additiveObservation_draw {X : Type} [MeasurableSpace X]
    (p : Measure X) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure p] [IsProbabilityMeasure ν]
    (g : X → Fin n → ℝ) (hg : Measurable g) (s : ℝ) :
    MeasurePreserving (fun t : (X × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (t.1.1, s • g t.1.1 + (s • t.1.2 + t.2)))
      ((p.prod ν).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      (additiveObservation s g p ν) := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have ho : MeasurePreserving
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) => (t.1, s • t.1 + t.2))
      (ν.prod γ) (quantizationGaussianJoint s ν) := ⟨by fun_prop, rfl⟩
  have hf : MeasurePreserving
      (fun t : ((Fin n → ℝ) × (Fin n → ℝ)) × X => (t.2, s • g t.2 + t.1.2))
      ((quantizationGaussianJoint s ν).prod p) (additiveObservation s g p ν) :=
    ⟨by fun_prop, rfl⟩
  exact hf.comp ((ho.prod (MeasurePreserving.id p)).comp
    (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc p ν γ)))

variable (a : ℝ) (ha : 0 < a)
  (hnoise : (tinNoiseLaw K N).map (fun z => Real.sqrt 2 • T
    (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) =
    Measure.pi (fun _ : Fin n => gaussianReal 0 1))

include ha hnoise in
/-- Undoing the common antenna gain and projecting the received vector
gives precisely the independent additive observation. -/
theorem projectedTin_law :
    (tinJointLaw H (scaledInputs μ a) j).map
      (Prod.map (fun x => a⁻¹ • x) (fun y => Real.sqrt 2 • T y)) =
    additiveObservation (Real.sqrt 2 * a) (projectedDirect H j T) (μ j)
      (projectedCrossLaw H j T μ) := by
  have hT := T.continuous_of_finiteDimensional.measurable
  have hs := measurePreserving_pi μ (scaledInputs μ a) (f := fun _ x => a • x)
    (fun _ => ⟨by fun_prop, rfl⟩)
  have ht : MeasurePreserving
      (fun t : (Fin K → Fin M → ℂ) × (TinNoiseIndex K N → ℝ) => (t.1 j, tinOutput H j t))
      ((Measure.pi (scaledInputs μ a)).prod (tinNoiseLaw K N))
      (tinJointLaw H (scaledInputs μ a) j) := ⟨by fun_prop, rfl⟩
  have hZ : MeasurePreserving (fun z : TinNoiseIndex K N → ℝ => Real.sqrt 2 • T
        (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) (tinNoiseLaw K N)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := ⟨by fun_prop, hnoise⟩
  have hphys := ht.comp (hs.prod (MeasurePreserving.id (tinNoiseLaw K N)))
  have hadd := (additiveObservation_draw (μ j) (projectedCrossLaw H j T μ)
    (projectedDirect H j T) (measurable_projectedDirect H j T) (Real.sqrt 2 * a)).comp
      ((projectedInput_pair H j T μ).prod hZ)
  rw [← hphys.map_eq, Measure.map_map (by fun_prop) hphys.measurable, ← hadd.map_eq]
  congr 1
  funext t
  change (a⁻¹ • a • t.1 j, Real.sqrt 2 • T (tinOutput H j (fun i => a • t.1 i, t.2))) = _
  rw [inv_smul_smul₀ ha.ne', projectedOutput_eq]
  rfl

include ha hnoise in
/-- Data processing for a projected coherent channel with standard
Gaussian quadratures after multiplication by √2. -/
theorem projectedTin_information_le :
    jointMutualInformation (additiveObservation (Real.sqrt 2 * a) (projectedDirect H j T)
      (μ j) (projectedCrossLaw H j T μ)) ≤
    jointMutualInformation (tinJointLaw H (scaledInputs μ a) j) := by
  rw [← projectedTin_law H j T μ a ha hnoise]
  have hT := T.continuous_of_finiteDimensional.measurable
  exact jointMutualInformation_map_le _ (by fun_prop) (by fun_prop)

open Lean in
run_cmd do
  for decl in #[``jointMutualInformation_map_le, ``scaledInputs_prob, ``measurable_projectedDirect,
      ``measurable_projectedCross, ``projectedCrossLaw_prob, ``projectedInput_pair,
      ``projectedOutput_eq, ``additiveObservation_draw, ``projectedTin_law,
      ``projectedTin_information_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
