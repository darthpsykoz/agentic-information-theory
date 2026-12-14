import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsConverseReplacement
import InfoTheory.Bridge.MrsGerber

/-! Operational universal thresholds and binary symmetric channels. -/

open MeasureTheory ENNReal Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

universe v

private theorem probability_add_smul_dirac {A : Type v} [MeasurableSpace A] (a b : A)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b) :=
  ⟨by
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem,
      mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- A binary symmetric channel with crossover probability `p`, using lifted
Boolean outputs and its two actual conditional laws. -/
noncomputable def binarySymmetric (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    BinaryObservation (ULift.{v} Bool) where
  plus := ENNReal.ofReal (1 - p) • Measure.dirac (ULift.up true) +
    ENNReal.ofReal p • Measure.dirac (ULift.up false)
  minus := ENNReal.ofReal (1 - p) • Measure.dirac (ULift.up false) +
    ENNReal.ofReal p • Measure.dirac (ULift.up true)
  plus_probability := probability_add_smul_dirac _ _ hp
  minus_probability := probability_add_smul_dirac _ _ hp

/-- Swapping the two observed signs exchanges the BSC's conditional laws. -/
theorem binarySymmetric_outputSymmetric (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binarySymmetric.{v} p hp).IsOutputSymmetric := by
  let f : ULift.{v} Bool → ULift.{v} Bool := fun x => ULift.up (!x.down)
  have hf : Function.Involutive f := by
    intro x
    cases x with
    | up b => cases b <;> rfl
  let e : ULift.{v} Bool ≃ᵐ ULift.{v} Bool :=
    ⟨hf.toPerm f, measurable_of_countable _, measurable_of_countable _⟩
  refine ⟨e, hf, ?_⟩
  · change (ENNReal.ofReal (1 - p) • Measure.dirac (ULift.up false) +
      ENNReal.ofReal p • Measure.dirac (ULift.up true)).map e =
      ENNReal.ofReal (1 - p) • Measure.dirac (ULift.up true) +
      ENNReal.ofReal p • Measure.dirac (ULift.up false)
    rw [Measure.map_add _ _ e.measurable, Measure.map_smul _ e.measurable.aemeasurable,
      Measure.map_smul _ e.measurable.aemeasurable, Measure.map_dirac' e.measurable,
      Measure.map_dirac' e.measurable]
    rfl

private noncomputable def fairBit : Measure (ULift.{v} Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (ULift.up true) + Measure.dirac (ULift.up false))

private theorem outputLaw_binarySymmetric (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binarySymmetric.{v} p hp).outputLaw = fairBit.{v} := by
  unfold outputLaw fairBit
  congr 1
  let a : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  let b : ℝ≥0∞ := ENNReal.ofReal p
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]
  let t : Measure (ULift.{v} Bool) := Measure.dirac (ULift.up true)
  let f : Measure (ULift.{v} Bool) := Measure.dirac (ULift.up false)
  change (a • t + b • f) + (a • f + b • t) = t + f
  calc
    _ = (a • t + b • t) + (a • f + b • f) := by abel
    _ = _ := by rw [← add_smul, ← add_smul, hab, one_smul, one_smul]

private noncomputable def inputDensity (p : ℝ) (x : ULift.{v} Bool) : ℝ≥0∞ :=
  if x.down then 2 * ENNReal.ofReal (1 - p) else 2 * ENNReal.ofReal p

private theorem withDensity_dirac (x : ULift.{v} Bool) (f : ULift.{v} Bool → ℝ≥0∞) :
    (Measure.dirac x).withDensity f = f x • Measure.dirac x := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, restrict_dirac]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, lintegral_dirac, smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
  · rw [ite_eq_right hx, lintegral_zero_measure, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hs, indicator_of_notMem hx, mul_zero]

private theorem fairBit_withDensity (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    fairBit.{v}.withDensity (inputDensity p) = (binarySymmetric.{v} p hp).plus := by
  unfold fairBit
  rw [withDensity_smul_measure, withDensity_add_measure, withDensity_dirac, withDensity_dirac, smul_add]
  simp only [smul_smul]
  change ((2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (1 - p))) • Measure.dirac (ULift.up true) +
    ((2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal p)) • Measure.dirac (ULift.up false) = _
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, one_mul]
  rfl

/-- The entropy of the actual BSC is the binary entropy of its crossover
probability. -/
theorem entropy_binarySymmetric (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binarySymmetric.{v} p hp).entropy = InfoTheory.binaryEntropy p := by
  let a := binarySymmetric.{v} p hp
  have hOutput : a.outputLaw = fairBit.{v} := outputLaw_binarySymmetric p hp
  have hpFair : IsProbabilityMeasure fairBit.{v} := by
    rw [← hOutput]
    infer_instance
  have h := Measure.rnDeriv_withDensity fairBit.{v} (measurable_of_countable (inputDensity p))
  rw [fairBit_withDensity p hp] at h
  change a.entropy = _
  rw [entropy_eq_binary_posterior, plusDensity, hOutput]
  have hf (x : ULift.{v} Bool) :
      InfoTheory.binaryEntropy ((inputDensity p x).toReal / 2) = InfoTheory.binaryEntropy p := by
    cases x with
    | up b =>
        cases b
        · simp [inputDensity, ENNReal.toReal_ofReal hp.1]
        · simp [inputDensity, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ← InfoTheory.Known.binaryEntropy_symm]
  change (∫ x, InfoTheory.binaryEntropy ((a.plus.rnDeriv fairBit.{v} x).toReal / 2) ∂fairBit.{v}) = _
  rw [integral_congr_ae (h.mono fun x hx => by rw [hx, hf])]
  simp

/-- Entropy-based decoding for the paper's actual density evolution. -/
def Decodes {I J Y : Type v} [Fintype I] [Fintype J] [MeasurableSpace Y]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) : Prop :=
  Tendsto (fun t => (densityVariable lam ρ c t).channel.entropy) atTop (𝓝 0)

/-- Decoding every BMS observation whose entropy is at most `s`. -/
def UniversallyDecodes {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (s : ℝ) : Prop :=
  ∀ (A : Type v) [MeasurableSpace A] (c : BinaryObservation A), c.IsOutputSymmetric →
    c.entropy ≤ s → Decodes lam ρ c

/-- The manuscript's universal BMS BP entropy threshold. -/
noncomputable def universalEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) : ℝ :=
  sSup {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ UniversallyDecodes lam ρ s}

theorem decodes_of_entropy_zero {I J Y : Type v} [Fintype I] [Fintype J] [MeasurableSpace Y]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) (hc : c.entropy = 0) :
    Decodes lam ρ c := by
  have h (t : ℕ) : (densityVariable lam ρ c t).channel.entropy = 0 := by
    have hb := densityVariable_entropy_antitone lam ρ c (Nat.zero_le t)
    change _ ≤ c.entropy at hb
    exact le_antisymm (hb.trans_eq hc) (densityVariable lam ρ c t).channel.entropy_nonneg
  unfold Decodes
  simp_rw [h]
  exact tendsto_const_nhds

theorem le_universalEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    {lam : DegreeLaw I} {ρ : DegreeLaw J} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : UniversallyDecodes lam ρ s) : s ≤ universalEntropyThreshold lam ρ := by
  let S : Set ℝ := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ UniversallyDecodes lam ρ x}
  have hb : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
  exact le_csSup hb ⟨hs, h⟩

/-- The general converse bounds the universal threshold by the design
redundancy. Each entropy value in the defining interval is realized by a BSC. -/
theorem universalEntropyThreshold_le_capacity {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) :
    universalEntropyThreshold lam ρ ≤ ρ.polynomialIntegral / lam.polynomialIntegral := by
  unfold universalEntropyThreshold
  apply csSup_le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro A _ c _ hc
    exact decodes_of_entropy_zero lam ρ c (le_antisymm hc c.entropy_nonneg)
  · intro s hs
    obtain ⟨hs, hAll⟩ := hs
    let p := InfoTheory.invBinaryEntropy s
    have hp := InfoTheory.Bridge.invBinaryEntropy_mem_Icc hs.1 hs.2
    have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    let c := binarySymmetric.{v} p hp'
    have hc : c.entropy = s := (entropy_binarySymmetric p hp').trans
      (InfoTheory.Bridge.binaryEntropy_invBinaryEntropy hs.1 hs.2)
    have hSym := binarySymmetric_outputSymmetric p hp'
    rw [← hc]
    exact entropy_le_capacity_of_decodes lam ρ c hSym (hAll _ c hSym hc.le)

/-- The BSC BP threshold over crossover probabilities in `[0,1/2]`. -/
noncomputable def binarySymmetricThreshold {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Icc (0 : ℝ) 1, p ≤ 1 / 2 ∧ Decodes lam ρ (binarySymmetric.{v} p hp)}

theorem le_binarySymmetricThreshold {I J : Type v} [Fintype I] [Fintype J]
    {lam : DegreeLaw I} {ρ : DegreeLaw J} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hp₁ : p ≤ 1 / 2) (h : Decodes lam ρ (binarySymmetric.{v} p hp)) :
    p ≤ binarySymmetricThreshold lam ρ := by
  let S : Set ℝ := {p : ℝ | ∃ hp : p ∈ Icc (0 : ℝ) 1, p ≤ 1 / 2 ∧ Decodes lam ρ (binarySymmetric.{v} p hp)}
  have hb : BddAbove S := ⟨1 / 2, fun _ hx => hx.choose_spec.1⟩
  exact le_csSup hb ⟨hp, hp₁, h⟩

theorem binarySymmetricThreshold_le_inverse {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hRate : ρ.polynomialIntegral / lam.polynomialIntegral = q) :
    binarySymmetricThreshold lam ρ ≤ InfoTheory.invBinaryEntropy q := by
  unfold binarySymmetricThreshold
  apply csSup_le
  · have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨0, hp, by norm_num, decodes_of_entropy_zero lam ρ _ ?_⟩
    rw [entropy_binarySymmetric]
    simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
  · intro p hp
    obtain ⟨hp, hp₁, hD⟩ := hp
    have h := entropy_le_capacity_of_decodes lam ρ _ (binarySymmetric_outputSymmetric p hp) hD
    rw [entropy_binarySymmetric, hRate] at h
    by_contra! hlt
    have hMono := InfoTheory.Bridge.binaryEntropy_strictMonoOn
      (InfoTheory.Bridge.invBinaryEntropy_mem_Icc hq.1 hq.2) ⟨hp.1, hp₁⟩ hlt
    rw [InfoTheory.Bridge.binaryEntropy_invBinaryEntropy hq.1 hq.2] at hMono
    exact (not_lt_of_ge h) hMono

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
