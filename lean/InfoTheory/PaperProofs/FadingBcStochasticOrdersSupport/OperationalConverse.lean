import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalFano
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalPower

/-! Block law and Fano's inequality for the actual coherent channel code. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The block channel indexed by the transmitted pair of messages. -/
noncomputable def FadingBroadcastCode.outputKernel {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ) :
    Kernel (Fin M₁ × Fin M₂) ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) :=
  ⟨fun m => fadingBroadcastBlockLaw μ₁ μ₂ (C.encode m), measurable_of_countable _⟩

instance {n M₁ M₂ : ℕ} (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsMarkovKernel (C.outputKernel μ₁ μ₂) :=
  ⟨fun m => (inferInstance : IsProbabilityMeasure (fadingBroadcastBlockLaw μ₁ μ₂ (C.encode m)))⟩

private noncomputable def uniformMessageMeasure (M : ℕ) [NeZero M] : Measure (Fin M) :=
  InfoTheory.Bridge.toMeasure (InfoTheory.ProbDist.uniform : InfoTheory.ProbDist (Fin M))

private instance (M : ℕ) [NeZero M] : IsProbabilityMeasure (uniformMessageMeasure M) := by
  unfold uniformMessageMeasure
  infer_instance

private theorem uniformMessageMeasure_singleton (M : ℕ) [NeZero M] (m : Fin M) :
    uniformMessageMeasure M {m} = (M : ℝ≥0∞)⁻¹ := by
  unfold uniformMessageMeasure
  rw [InfoTheory.Bridge.toMeasure_singleton]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  simp [InfoTheory.ProbDist.uniform, one_div, ENNReal.ofReal_inv_of_pos hM]

/-- Both messages are uniform and independent before the channel is run. -/
noncomputable def FadingBroadcastCode.jointLaw {n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ) :
    Measure ((Fin M₁ × Fin M₂) × ((Fin n → CoherentOutput) × (Fin n → CoherentOutput))) :=
  ((uniformMessageMeasure M₁).prod (uniformMessageMeasure M₂)) ⊗ₘ C.outputKernel μ₁ μ₂

instance {n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (C : FadingBroadcastCode n M₁ M₂)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (C.jointLaw μ₁ μ₂) := by
  unfold FadingBroadcastCode.jointLaw
  infer_instance

/-- The union-of-error event agrees exactly with the finite-code average. -/
theorem FadingBroadcastCode.jointLaw_error_eq {n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ((C.jointLaw μ₁ μ₂) {z | C.decode₁ z.2.1 ≠ z.1.1 ∨
      C.decode₂ z.2.2 ≠ z.1.2}).toReal = C.averageError μ₁ μ₂ := by
  have hs : MeasurableSet {z : (Fin M₁ × Fin M₂) ×
        ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) |
        C.decode₁ z.2.1 ≠ z.1.1 ∨ C.decode₂ z.2.2 ≠ z.1.2} :=
    (measurableSet_eq_fun (C.measurable_decode₁.comp (measurable_fst.comp measurable_snd))
      (measurable_fst.comp measurable_fst)).compl.union
      ((measurableSet_eq_fun (C.measurable_decode₂.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp measurable_fst)).compl)
  unfold FadingBroadcastCode.jointLaw FadingBroadcastCode.averageError
  rw [Measure.compProd_apply hs, lintegral_fintype, ENNReal.toReal_sum]
  · have hsingleton (m : Fin M₁ × Fin M₂) :
        (uniformMessageMeasure M₁).prod (uniformMessageMeasure M₂) {m} =
          (M₁ : ℝ≥0∞)⁻¹ * (M₂ : ℝ≥0∞)⁻¹ := by
      rw [← singleton_prod_singleton, Measure.prod_prod, uniformMessageMeasure_singleton,
        uniformMessageMeasure_singleton]
    simp only [hsingleton, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    change (∑ m : Fin M₁ × Fin M₂,
        C.errorAt μ₁ μ₂ m * ((M₁ : ℝ)⁻¹ * (M₂ : ℝ)⁻¹)) = _
    rw [← Finset.sum_mul, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

private theorem fadingUniform_fst_map {M₁ M₂ Y₁ Y₂ : Type*}
    [MeasurableSpace M₁] [MeasurableSpace M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (ρ : Measure ((M₁ × M₂) × (Y₁ × Y₂))) :
    (ρ.map (fun z => (z.1.1, z.2.1))).fst = ρ.fst.fst := by
  unfold Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst measurable_fst]
  rfl

private theorem fadingUniform_snd_map {M₁ M₂ Y₁ Y₂ : Type*}
    [MeasurableSpace M₁] [MeasurableSpace M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (ρ : Measure ((M₁ × M₂) × (Y₁ × Y₂))) :
    (ρ.map (fun z => (z.1.2, z.2.2))).fst = ρ.fst.snd := by
  unfold Measure.fst Measure.snd
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_snd measurable_fst]
  rfl

/-- The two Fano estimates for the actual coherent receiver laws and actual
union error of the deterministic code. -/
theorem FadingBroadcastCode.receiver_fano {n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let ρ := C.jointLaw μ₁ μ₂
    let ρ₁ := ρ.map (fun z => (z.1.1, z.2.1))
    let ρ₂ := ρ.map (fun z => (z.1.2, z.2.2))
    let e := C.averageError μ₁ μ₂
    (Real.log M₁ ≤ (jointInformation ρ₁).toReal + Real.log 2 + e * Real.log M₁) ∧
      (Real.log M₂ ≤ (jointInformation ρ₂).toReal + Real.log 2 + e * Real.log M₂) := by
  intro ρ ρ₁ ρ₂ e
  have hm₁ : Measurable (fun z : (Fin M₁ × Fin M₂) ×
      ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) => (z.1.1, z.2.1)) := by fun_prop
  have hm₂ : Measurable (fun z : (Fin M₁ × Fin M₂) ×
      ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) => (z.1.2, z.2.2)) := by fun_prop
  let hP₁ : IsProbabilityMeasure ρ₁ := (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  let hP₂ : IsProbabilityMeasure ρ₂ := (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  have hfirst₁ : ρ₁.fst = uniformMessageMeasure M₁ := by
    rw [fadingUniform_fst_map, show ρ = C.jointLaw μ₁ μ₂ from rfl, FadingBroadcastCode.jointLaw,
      Measure.fst_compProd, Measure.fst_prod]
  have hfirst₂ : ρ₂.fst = uniformMessageMeasure M₂ := by
    rw [fadingUniform_snd_map, show ρ = C.jointLaw μ₁ μ₂ from rfl, FadingBroadcastCode.jointLaw,
      Measure.fst_compProd, Measure.snd_prod]
  have hF₁ := continuous_uniformMessage_fano_full ρ₁
    (show 0 < Fintype.card (Fin M₁) by simp [Nat.pos_of_neZero])
    (fun m => by rw [hfirst₁, Fintype.card_fin, uniformMessageMeasure_singleton])
    C.decode₁ C.measurable_decode₁
  have hF₂ := continuous_uniformMessage_fano_full ρ₂
    (show 0 < Fintype.card (Fin M₂) by simp [Nat.pos_of_neZero])
    (fun m => by rw [hfirst₂, Fintype.card_fin, uniformMessageMeasure_singleton])
    C.decode₂ C.measurable_decode₂
  have hE₁ : (ρ₁ {z | C.decode₁ z.2 ≠ z.1}).toReal ≤ e := by
    change (ρ.map (fun z => (z.1.1, z.2.1)) {z | C.decode₁ z.2 ≠ z.1}).toReal ≤
      C.averageError μ₁ μ₂
    rw [← C.jointLaw_error_eq μ₁ μ₂]
    have hset : MeasurableSet {z : Fin M₁ × (Fin n → CoherentOutput) | C.decode₁ z.2 ≠ z.1} :=
      (measurableSet_eq_fun (C.measurable_decode₁.comp measurable_snd) measurable_fst).compl
    rw [Measure.map_apply hm₁ hset]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hh => Or.inl hh))
  have hE₂ : (ρ₂ {z | C.decode₂ z.2 ≠ z.1}).toReal ≤ e := by
    change (ρ.map (fun z => (z.1.2, z.2.2)) {z | C.decode₂ z.2 ≠ z.1}).toReal ≤
      C.averageError μ₁ μ₂
    rw [← C.jointLaw_error_eq μ₁ μ₂]
    have hset : MeasurableSet {z : Fin M₂ × (Fin n → CoherentOutput) | C.decode₂ z.2 ≠ z.1} :=
      (measurableSet_eq_fun (C.measurable_decode₂.comp measurable_snd) measurable_fst).compl
    rw [Measure.map_apply hm₂ hset]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hh => Or.inr hh))
  simp only [Fintype.card_fin] at hF₁ hF₂
  exact ⟨hF₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right hE₁
      (Real.log_natCast_nonneg _)) _),
    hF₂.trans (add_le_add_right (mul_le_mul_of_nonneg_right hE₂
      (Real.log_natCast_nonneg _)) _)⟩

/-- The exact message count in the coding definition, with rate in nats. -/
noncomputable def fadingMessageCount (n : ℕ) (R : ℝ) : ℕ :=
  ⌈Real.exp ((n : ℝ)*R)⌉₊

instance (n : ℕ) (R : ℝ) : NeZero (fadingMessageCount n R) :=
  ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩

theorem fadingMessageCount_log_bounds (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (n : ℝ)*R ≤ Real.log (fadingMessageCount n R) ∧
      Real.log (fadingMessageCount n R) ≤ (n : ℝ)*R + Real.log 2 := by
  let v := (n : ℝ)*R
  have hpos : 0 < Real.exp v := Real.exp_pos _
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) hR
  have hceil : Real.exp v ≤ (fadingMessageCount n R : ℝ) := Nat.le_ceil _
  refine ⟨by simpa [v] using Real.log_le_log hpos hceil, ?_⟩
  have hlt : (fadingMessageCount n R : ℝ) < Real.exp v + 1 := Nat.ceil_lt_add_one hpos.le
  have hbound := Real.log_le_log (hpos.trans_le hceil)
    (hlt.le.trans (show Real.exp v+1 ≤ 2*Real.exp v from
      by linarith only [Real.one_le_exp_iff.mpr hv]))
  rw [Real.log_mul (by norm_num) hpos.ne', Real.log_exp] at hbound
  linarith only [hbound]

/-- Finite-block Fano bounds at the actual ceiling message counts used in
the manuscript, expressed in nats per block. -/
theorem FadingBroadcastCode.rate_fano {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (C : FadingBroadcastCode n (fadingMessageCount n R₁) (fadingMessageCount n R₂))
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let ρ := C.jointLaw μ₁ μ₂
    let ρ₁ := ρ.map (fun z => (z.1.1, z.2.1))
    let ρ₂ := ρ.map (fun z => (z.1.2, z.2.2))
    let e := C.averageError μ₁ μ₂
    ((n : ℝ)*R₁ ≤ (jointInformation ρ₁).toReal + Real.log 2 + e * ((n : ℝ)*R₁+Real.log 2)) ∧
      ((n : ℝ)*R₂ ≤ (jointInformation ρ₂).toReal + Real.log 2 + e * ((n : ℝ)*R₂+Real.log 2)) := by
  intro ρ ρ₁ ρ₂ e
  have he : 0 ≤ e := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨hf₁, hf₂⟩ := C.receiver_fano μ₁ μ₂
  have h₁ := fadingMessageCount_log_bounds n hR₁
  have h₂ := fadingMessageCount_log_bounds n hR₂
  exact ⟨h₁.1.trans (hf₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₁.2 he) _)),
    h₂.1.trans (hf₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₂.2 he) _))⟩

open Lean in
run_cmd do
  for result in #[``FadingBroadcastCode.jointLaw_error_eq, ``FadingBroadcastCode.receiver_fano,
      ``fadingMessageCount_log_bounds, ``FadingBroadcastCode.rate_fano] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
