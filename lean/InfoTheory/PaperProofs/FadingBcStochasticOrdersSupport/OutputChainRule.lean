import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

/-! The relative-entropy chain rule for exposing one more observed
coordinate, in the form needed for a broadcast converse telescope. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

section OutputChain

variable {X T Y : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]

/-- Conditional mutual information between the source and the new output
coordinate given the shared observation. For each realization of the
source and observation, the two measures compared here are the actual
regular conditional output laws with and without the source. -/
noncomputable def jointOutputConditionalInformation (ρ : Measure (X × (T × Y)))
    [IsProbabilityMeasure ρ] : ℝ≥0∞ :=
  let J := ρ.map (MeasurableEquiv.prodAssoc.symm : X × (T × Y) ≃ᵐ (X × T) × Y)
  letI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.prodAssoc.symm : X × (T × Y) ≃ᵐ (X × T) × Y).measurable.aemeasurable).mpr
      inferInstance
  ∫⁻ p, klDiv (J.condKernel p) (ρ.snd.condKernel p.2) ∂J.fst

/-- The exact information increment on adjoining an observed coordinate,
with extended values throughout the chain rule. -/
theorem jointInformation_output_chain (ρ : Measure (X × (T × Y))) [IsProbabilityMeasure ρ] :
    jointInformation ρ =
      jointInformation (ρ.map (fun z => (z.1, z.2.1))) + jointOutputConditionalInformation ρ := by
  let E : X × (T × Y) ≃ᵐ (X × T) × Y := MeasurableEquiv.prodAssoc.symm
  let J := ρ.map E
  let R := ρ.snd
  let hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  let K : Kernel (X × T) Y := R.condKernel.comap Prod.snd (by fun_prop)
  have hK : (Kernel.const X R.fst ⊗ₖ K) = Kernel.const X R := by
    ext x s hs
    rw [Kernel.compProd_apply hs, Kernel.const_apply, Kernel.const_apply]
    calc
      _ = (R.fst ⊗ₘ R.condKernel) s := by rw [Measure.compProd_apply hs]; rfl
      _ = _ := congrArg (fun μ : Measure (T × Y) => μ s) (R.disintegrate R.condKernel)
  have hRef : (ρ.fst.prod R).map E = (ρ.fst.prod R.fst) ⊗ₘ K := by
    rw [← Measure.compProd_const, ← hK]
    change (ρ.fst ⊗ₘ (Kernel.const X R.fst ⊗ₖ K)).map MeasurableEquiv.prodAssoc.symm = _
    rw [Measure.compProd_assoc, Measure.compProd_const]
  have hJF : J.fst = ρ.map (fun z => (z.1, z.2.1)) := by
    rw [show J = ρ.map E from rfl, Measure.fst, Measure.map_map measurable_fst E.measurable]
    rfl
  have hMarg₁ : J.fst.fst = ρ.fst := by
    rw [hJF, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hMarg₂ : J.fst.snd = R.fst := by
    rw [hJF, Measure.snd, Measure.map_map measurable_snd (by fun_prop), show R = ρ.snd from rfl,
      Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd]
    rfl
  have hKL := flash_klDiv_map_equiv ρ (ρ.fst.prod ρ.snd) E
  change klDiv J ((ρ.fst.prod R).map E) = jointInformation ρ at hKL
  rw [hRef, ← J.disintegrate J.condKernel, klDiv_compProd_eq_add, ← hMarg₁, ← hMarg₂,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral] at hKL
  rw [← hJF, ← hKL]
  rfl

end OutputChain

/-- If only the last observed coordinate changes, the shared-coordinate
information cancels. The identity retains meaning when information is
infinite. -/
theorem jointInformation_replace_output {X T Y₁ Y₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    (ρ₁ : Measure (X × (T × Y₁))) (ρ₂ : Measure (X × (T × Y₂)))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : ρ₁.map (fun z => (z.1, z.2.1)) = ρ₂.map (fun z => (z.1, z.2.1))) :
    jointInformation ρ₁ + jointOutputConditionalInformation ρ₂ =
      jointInformation ρ₂ + jointOutputConditionalInformation ρ₁ := by
  rw [jointInformation_output_chain ρ₁, jointInformation_output_chain ρ₂, h]
  ac_rfl

/-- The real-valued change in information when both full observations have
finite information. Finiteness of each increment follows from its chain
identity. -/
theorem jointInformation_replace_output_toReal {X T Y₁ Y₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [StandardBorelSpace Y₁] [Nonempty Y₁] [StandardBorelSpace Y₂] [Nonempty Y₂]
    (ρ₁ : Measure (X × (T × Y₁))) (ρ₂ : Measure (X × (T × Y₂)))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : ρ₁.map (fun z => (z.1, z.2.1)) = ρ₂.map (fun z => (z.1, z.2.1)))
    (h₁ : jointInformation ρ₁ ≠ ⊤) (h₂ : jointInformation ρ₂ ≠ ⊤) :
    (jointInformation ρ₁).toReal - (jointInformation ρ₂).toReal =
      (jointOutputConditionalInformation ρ₁).toReal - (jointOutputConditionalInformation ρ₂).toReal := by
  have he₁ : jointOutputConditionalInformation ρ₁ ≠ ⊤ := ne_top_of_le_ne_top h₁ (by
    rw [jointInformation_output_chain ρ₁]
    exact le_add_self)
  have he₂ : jointOutputConditionalInformation ρ₂ ≠ ⊤ := ne_top_of_le_ne_top h₂ (by
    rw [jointInformation_output_chain ρ₂]
    exact le_add_self)
  have h' := congrArg ENNReal.toReal (jointInformation_replace_output ρ₁ ρ₂ h)
  rw [ENNReal.toReal_add h₁ he₂, ENNReal.toReal_add h₂ he₁] at h'
  linear_combination h'

private noncomputable def fadingHybridLetter {n : ℕ} (μ₁ μ₂ : Measure ℂ) (k : ℕ)
    (x : Fin n → ℂ) (i : Fin n) : Measure CoherentOutput :=
  fadingReceiverKernel (if i.val < k then μ₁ else μ₂) (x i)

private instance {n : ℕ} (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) (x : Fin n → ℂ) (i : Fin n) : IsProbabilityMeasure (fadingHybridLetter μ₁ μ₂ k x i) := by
  unfold fadingHybridLetter
  split <;> infer_instance

/-- The hybrid observation uses receiver 1 in the first `k` positions and
receiver 2 afterwards, with the transmitted word fixed. -/
noncomputable def fadingHybridBlockLaw {n : ℕ} (μ₁ μ₂ : Measure ℂ) (k : ℕ)
    (x : Fin n → ℂ) : Measure (Fin n → CoherentOutput) :=
  Measure.pi (fadingHybridLetter μ₁ μ₂ k x)

theorem fadingHybridBlockLaw_endpoints {n : ℕ} (μ₁ μ₂ : Measure ℂ) (x : Fin n → ℂ) :
    fadingHybridBlockLaw μ₁ μ₂ n x = (Measure.pi fun i => fadingReceiverKernel μ₁ (x i)) ∧
      fadingHybridBlockLaw μ₁ μ₂ 0 x = (Measure.pi fun i => fadingReceiverKernel μ₂ (x i)) := by
  have h₁ : fadingHybridLetter μ₁ μ₂ n x = fun i => fadingReceiverKernel μ₁ (x i) := by
    funext i
    simp [fadingHybridLetter, i.isLt]
  have h₂ : fadingHybridLetter μ₁ μ₂ 0 x = fun i => fadingReceiverKernel μ₂ (x i) := by
    funext i
    simp [fadingHybridLetter]
  exact ⟨congrArg Measure.pi h₁, congrArg Measure.pi h₂⟩

/-- Two adjacent hybrid laws have the same distribution of all other
coordinates and use the correct receiver law at the changed coordinate.
Both exact product identities allow arbitrary complex input words. -/
theorem fadingHybridBlockLaw_split {n : ℕ} (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (x : Fin (n+1) → ℂ)
    (i : Fin (n+1)) :
    let split := fun y : Fin (n+1) → CoherentOutput => ((fun j => y (i.succAbove j)), y i)
    let rest := Measure.pi fun j => fadingHybridLetter μ₁ μ₂ i.val x (i.succAbove j)
    (fadingHybridBlockLaw μ₁ μ₂ i.val x).map split =
      rest.prod (fadingReceiverKernel μ₂ (x i)) ∧
      (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) x).map split =
        rest.prod (fadingReceiverKernel μ₁ (x i)) := by
  intro split rest
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => CoherentOutput) i
  have hs (k : ℕ) : (fadingHybridBlockLaw μ₁ μ₂ k x).map split =
      (Measure.pi fun j => fadingHybridLetter μ₁ μ₂ k x (i.succAbove j)).prod
        (fadingHybridLetter μ₁ μ₂ k x i) := by
    change (Measure.pi (fadingHybridLetter μ₁ μ₂ k x)).map (Prod.swap ∘ E) = _
    rw [← Measure.map_map measurable_swap E.measurable,
      (measurePreserving_piFinSuccAbove (fadingHybridLetter μ₁ μ₂ k x) i).map_eq, Measure.prod_swap]
  have he (j : Fin n) : fadingHybridLetter μ₁ μ₂ (i.val+1) x (i.succAbove j) =
      fadingHybridLetter μ₁ μ₂ i.val x (i.succAbove j) := by
    have hj : (i.succAbove j).val ≠ i.val := fun h => i.succAbove_ne j (Fin.ext h)
    have hiff : ((i.succAbove j).val < i.val+1) ↔ ((i.succAbove j).val < i.val) := by omega
    unfold fadingHybridLetter
    by_cases h : (i.succAbove j).val < i.val
    · simp [h, hiff.mpr h]
    · have hn : ¬ (i.succAbove j).val < i.val+1 := fun g => h (hiff.mp g)
      simp [h, hn]
  constructor
  · rw [hs]
    simp [fadingHybridLetter, rest]
  · rw [hs, show (fun j => fadingHybridLetter μ₁ μ₂ (i.val+1) x (i.succAbove j)) =
        (fun j => fadingHybridLetter μ₁ μ₂ i.val x (i.succAbove j)) from funext he]
    simp [fadingHybridLetter, rest]

open Lean in
run_cmd do
  for result in #[``jointInformation_output_chain, ``jointInformation_replace_output,
      ``jointInformation_replace_output_toReal, ``fadingHybridBlockLaw_endpoints,
      ``fadingHybridBlockLaw_split] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
