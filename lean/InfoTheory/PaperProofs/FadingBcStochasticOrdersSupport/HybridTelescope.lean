import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OutputChainRule
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalFano

/-! Finite-block hybrid telescoping under the actual coherent observation
law. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A message-indexed coherent hybrid channel for a deterministic encoder. -/
noncomputable def fadingHybridKernel {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (μ₁ μ₂ : Measure ℂ) (k : ℕ) (x : A → Fin n → ℂ) :
    Kernel A (Fin n → CoherentOutput) :=
  Kernel.ofFunOfCountable (fun a => fadingHybridBlockLaw μ₁ μ₂ k (x a))

instance {A : Type*} [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A] {n : ℕ}
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) (x : A → Fin n → ℂ) : IsMarkovKernel (fadingHybridKernel μ₁ μ₂ k x) := by
  constructor
  intro a
  change IsProbabilityMeasure (fadingHybridBlockLaw μ₁ μ₂ k (x a))
  unfold fadingHybridBlockLaw
  infer_instance

/-- Put the shared observations before the coordinate being switched. -/
noncomputable def fadingHybridOutputSplit {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → CoherentOutput) ≃ᵐ (Fin n → CoherentOutput) × CoherentOutput :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => CoherentOutput) i).trans
    (MeasurableEquiv.prodComm : CoherentOutput × (Fin n → CoherentOutput) ≃ᵐ
      (Fin n → CoherentOutput) × CoherentOutput)

/-- The distribution of messages and observed coordinates after the
coordinate in an adjacent hybrid comparison is distinguished. -/
noncomputable def fadingHybridSplitJoint {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (ν : Measure A)
    (μ₁ μ₂ : Measure ℂ) (x : A → Fin (n+1) → ℂ) (i : Fin (n+1)) (k : ℕ) :
    Measure (A × ((Fin n → CoherentOutput) × CoherentOutput)) :=
  (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ k x).map
    ((MeasurableEquiv.refl A).prodCongr (fadingHybridOutputSplit i))

instance {A : Type*} [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A] {n : ℕ}
    (ν : Measure A) [IsProbabilityMeasure ν] (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (x : A → Fin (n+1) → ℂ)
    (i : Fin (n+1)) (k : ℕ) :
    IsProbabilityMeasure (fadingHybridSplitJoint ν μ₁ μ₂ x i k) :=
  (Measure.isProbabilityMeasure_map_iff
    ((MeasurableEquiv.refl A).prodCongr (fadingHybridOutputSplit i)).measurable.aemeasurable).mpr
    inferInstance

/-- Neighbouring hybrids retain the same joint law of the source and all
coordinates other than the one replaced. -/
theorem fadingHybridSplitJoint_shared {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : A → Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)).map (fun z => (z.1, z.2.1)) =
      (fadingHybridSplitJoint ν μ₁ μ₂ x i i.val).map (fun z => (z.1, z.2.1)) := by
  let E := fadingHybridOutputSplit i
  let f (y : Fin (n+1) → CoherentOutput) := (E y).1
  have hf : Measurable f := measurable_fst.comp E.measurable
  have hr (k : ℕ) : (fadingHybridSplitJoint ν μ₁ μ₂ x i k).map (fun z => (z.1, z.2.1)) =
      ν ⊗ₘ (fadingHybridKernel μ₁ μ₂ k x).map f := by
    unfold fadingHybridSplitJoint
    rw [Measure.map_map (by fun_prop) ((MeasurableEquiv.refl A).prodCongr E).measurable,
      Measure.compProd_map hf]
    rfl
  rw [hr, hr]
  suffices (fadingHybridKernel μ₁ μ₂ (i.val+1) x).map f =
      (fadingHybridKernel μ₁ μ₂ i.val x).map f by rw [this]
  ext a s hs
  have hK (k : ℕ) : (fadingHybridKernel μ₁ μ₂ k x).map f a =
      (((fadingHybridBlockLaw μ₁ μ₂ k (x a)).map E).fst) := by
    rw [Kernel.map_apply _ hf, Measure.fst, Measure.map_map measurable_fst E.measurable]
    rfl
  obtain ⟨hleft, hright⟩ := fadingHybridBlockLaw_split μ₁ μ₂ (x a) i
  change (fadingHybridBlockLaw μ₁ μ₂ i.val (x a)).map E = _ at hleft
  change (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) (x a)).map E = _ at hright
  rw [hK, hK, hleft, hright, Measure.fst_prod, Measure.fst_prod]

private theorem sum_hybrid_difference (v : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (v (i.val+1)-v i.val)) = v n-v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, (v (i.val+1)-v i.val)) + (v (n+1)-v n) = v (n+1)-v 0
      rw [ih]
      ring

/-- The telescoping identity for the actual fading block laws of a
deterministic encoder and a countable source. Each summand is the change in
information at one real channel coordinate given the common hybrid output. -/
theorem fadingHybrid_information_telescope {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : A → Fin (n+1) → ℂ)
    (hfin : ∀ k ≤ n+1, jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ k x) ≠ ⊤) :
    (jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ (n+1) x)).toReal -
        (jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ 0 x)).toReal =
      ∑ i : Fin (n+1),
        ((jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1))).toReal -
          (jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i i.val)).toReal) := by
  let v (k : ℕ) := (jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ k x)).toReal
  change v (n+1)-v 0 = _
  rw [← sum_hybrid_difference v (n+1)]
  apply Finset.sum_congr rfl
  intro i _
  have hMI (k : ℕ) : jointInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i k) =
      jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ k x) :=
    jointInformation_map_snd_equiv _ (fadingHybridOutputSplit i)
  have hnew : jointInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)) ≠ ⊤ := by
    rw [hMI]
    exact hfin _ i.isLt
  have hold : jointInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i i.val) ≠ ⊤ := by
    rw [hMI]
    exact hfin _ i.isLt.le
  have h := jointInformation_replace_output_toReal _ _
    (fadingHybridSplitJoint_shared ν μ₁ μ₂ x i) hnew hold
  rw [hMI, hMI] at h
  exact h

/-- Uniform finite private messages meet the finiteness requirement at
every actual hybrid observation. -/
theorem fadingHybrid_information_finite {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    (hA : 0 < Fintype.card A) (hν : ∀ a : A, ν {a} = (Fintype.card A : ℝ≥0∞)⁻¹)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : A → Fin n → ℂ) (k : ℕ) :
    jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ k x) ≠ ⊤ :=
  uniform_jointInformation_ne_top _ hA (by rwa [Measure.fst_compProd])

open Lean in
run_cmd do
  for result in #[``fadingHybridSplitJoint_shared, ``fadingHybrid_information_telescope,
      ``fadingHybrid_information_finite] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
