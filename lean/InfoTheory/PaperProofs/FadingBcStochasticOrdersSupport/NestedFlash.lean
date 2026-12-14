import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation
import Mathlib.Probability.Kernel.Posterior

/-! The exact binary nested-flash experiment and its coherent mutual information. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

section BinaryChain

variable {Y : Type*} [MeasurableSpace Y]

private theorem flashOutput_eq_bind (p : ℝ) (κ : Kernel Bool Y) :
    flashOutput p κ = κ ∘ₘ flashBinaryLaw p := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, flashBinaryLaw_lintegral]
  simp [flashOutput, add_apply, smul_apply]

/-- The binary-input divergence to a fixed output law splits into the output
divergence and the mutual information, without any finiteness subtraction. -/
private theorem flashBinary_relative_chain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (κ : Kernel Bool Y) [IsMarkovKernel κ] (M : Measure Y) [IsProbabilityMeasure M] :
    ENNReal.ofReal (1 - p) * klDiv (κ false) M + ENNReal.ofReal p * klDiv (κ true) M =
      klDiv (flashOutput p κ) M + jointInformation (flashBinaryLaw p ⊗ₘ κ) := by
  let B := flashBinaryLaw p
  let : IsProbabilityMeasure B := flashBinaryLaw_probability p hp0 hp1
  let R := κ ∘ₘ B
  let J := B ⊗ₘ κ
  let η := κ†B
  have hs (ν : Measure Y) [IsProbabilityMeasure ν] :
      klDiv (J.map Prod.swap) (ν.prod B) = klDiv J (B.prod ν) := by
    rw [← Measure.prod_swap]
    exact flash_klDiv_map_equiv _ _ (MeasurableEquiv.prodComm : Bool × Y ≃ᵐ Y × Bool)
  have h := klDiv_compProd_eq_add R M η (Kernel.const Y B)
  rw [show R ⊗ₘ η = J.map Prod.swap from compProd_posterior_eq_map_swap,
    Measure.compProd_const, Measure.compProd_const, hs M, hs R] at h
  have hj : jointInformation J = klDiv J (B.prod R) := by
    rw [jointInformation, show J = B ⊗ₘ κ from rfl, Measure.fst_compProd, Measure.snd_compProd]
  rw [flashOutput_eq_bind, hj, ← h, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral, flashBinaryLaw_lintegral,
    Kernel.const_apply, Kernel.const_apply]

/-- The binary gate sets the signal bit to false for an inactive auxiliary and
uses the inner Bernoulli law for an active auxiliary. -/
noncomputable def nestedFlashGate (r : ℝ) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable (fun u => if u then flashBinaryLaw r else Measure.dirac false)

private theorem nestedFlashGate_apply (r : ℝ) (u : Bool) :
    nestedFlashGate r u = if u then flashBinaryLaw r else Measure.dirac false := rfl

private theorem nestedFlashGate_markov {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (nestedFlashGate r) := by
  constructor
  intro u
  cases u
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac false))
  · exact flashBinaryLaw_probability r hr0 hr1

private theorem nestedFlashGate_bind (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hqr : q * r ≤ 1) :
    nestedFlashGate r ∘ₘ flashBinaryLaw q = flashBinaryLaw (q * r) := by
  let : IsMarkovKernel (nestedFlashGate r) := nestedFlashGate_markov hr0 hr1
  have hcoef : ENNReal.ofReal (1 - q) + ENNReal.ofReal q * ENNReal.ofReal (1 - r) =
      ENNReal.ofReal (1 - q * r) := by
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (sub_nonneg.mpr hq1)
      (mul_nonneg hq0 (sub_nonneg.mpr hr1))]
    congr 1
    ring
  have hprod : ENNReal.ofReal q * ENNReal.ofReal r = ENNReal.ofReal (q * r) :=
    (ENNReal.ofReal_mul hq0).symm
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), flashBinaryLaw_lintegral]
  simp only [nestedFlashGate_apply, Bool.false_eq_true, if_false, if_true, flashBinaryLaw,
    add_apply, smul_apply, smul_eq_mul, mul_add, ← mul_assoc, ← add_assoc]
  rw [← add_mul, hcoef, hprod]

private theorem nestedFlash_rows (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (κ : Kernel Bool Y) [IsMarkovKernel κ] :
    (κ ∘ₖ nestedFlashGate r) false = κ false ∧
      (κ ∘ₖ nestedFlashGate r) true = flashOutput r κ := by
  let : IsMarkovKernel (nestedFlashGate r) := nestedFlashGate_markov hr0 hr1
  constructor
  · ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, nestedFlashGate_apply]
    simp
  · ext s hs
    have hg : nestedFlashGate r true = flashBinaryLaw r := by simp [nestedFlashGate_apply]
    rw [Kernel.comp_apply' _ _ _ hs, hg, flashOutput_eq_bind,
      Measure.bind_apply hs κ.aemeasurable]

/-- The exact nested flash chain rule for an arbitrary binary-input Borel
channel, phrased as an addition in the extended nonnegative reals. -/
theorem nestedFlash_binary_chain (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (κ : Kernel Bool Y) [IsMarkovKernel κ] :
    jointInformation (flashBinaryLaw (q * r) ⊗ₘ κ) =
      jointInformation (flashBinaryLaw q ⊗ₘ (κ ∘ₖ nestedFlashGate r)) +
        ENNReal.ofReal q * jointInformation (flashBinaryLaw r ⊗ₘ κ) := by
  let : IsMarkovKernel (nestedFlashGate r) := nestedFlashGate_markov hr0 hr1
  have hqr0 := mul_nonneg hq0 hr0
  have hqr1 : q * r ≤ 1 := (mul_le_mul_of_nonneg_left hr1 hq0).trans (by simpa using hq1)
  let M := flashOutput (q * r) κ
  have hM : flashOutput q (κ ∘ₖ nestedFlashGate r) = M := by
    rw [flashOutput_eq_bind, ← Measure.comp_assoc,
      nestedFlashGate_bind q r hq0 hq1 hr0 hr1 hqr1, ← flashOutput_eq_bind]
  let : IsProbabilityMeasure (flashBinaryLaw (q * r)) :=
    flashBinaryLaw_probability _ hqr0 hqr1
  let : IsProbabilityMeasure M := by unfold M; rw [flashOutput_eq_bind]; infer_instance
  have hrows := nestedFlash_rows r hr0 hr1 κ
  have hcoef : ENNReal.ofReal (1 - q) + ENNReal.ofReal q * ENNReal.ofReal (1 - r) =
      ENNReal.ofReal (1 - q * r) := by
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (sub_nonneg.mpr hq1)
      (mul_nonneg hq0 (sub_nonneg.mpr hr1))]
    congr 1
    ring
  have hprod : ENNReal.ofReal q * ENNReal.ofReal r = ENNReal.ofReal (q * r) :=
    (ENNReal.ofReal_mul hq0).symm
  rw [flashBinary_jointInformation (q * r) hqr0 hqr1,
    flashBinary_jointInformation q hq0 hq1, hM, hrows.1, hrows.2]
  change ENNReal.ofReal (1 - q * r) * klDiv (κ false) M +
    ENNReal.ofReal (q * r) * klDiv (κ true) M = _
  rw [add_assoc, ← mul_add, ← flashBinary_relative_chain r hr0 hr1 κ M,
    mul_add, ← add_assoc, ← mul_assoc, ← add_mul, hcoef, ← mul_assoc, hprod]

end BinaryChain

section Coherent

private theorem flashSymbol_measurable (Δ : ℝ) : Measurable (flashSymbol Δ) :=
  measurable_of_countable _

private theorem flashProbability_le_one {a Δ : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a * Δ^2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg Δ)

private theorem flashProbability_mul (b c Δ : ℝ) :
    Real.exp (-b * Δ^2) * Real.exp (-c * Δ^2) = Real.exp (-(b + c) * Δ^2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Joint law of the binary auxiliary and physical complex input under nested flash. -/
noncomputable def nestedFlashInputJoint (b c Δ : ℝ) : Measure (Bool × ℂ) :=
  flashBinaryLaw (Real.exp (-b * Δ^2)) ⊗ₘ
    (nestedFlashGate (Real.exp (-c * Δ^2))).map (flashSymbol Δ)

theorem nestedFlashInputJoint_probability (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsProbabilityMeasure (nestedFlashInputJoint b c Δ) := by
  let : IsProbabilityMeasure (flashBinaryLaw (Real.exp (-b * Δ^2))) :=
    flashBinaryLaw_probability _ (Real.exp_nonneg _) (flashProbability_le_one hb)
  let : IsMarkovKernel (nestedFlashGate (Real.exp (-c * Δ^2))) :=
    nestedFlashGate_markov (Real.exp_nonneg _) (flashProbability_le_one hc)
  let : IsMarkovKernel ((nestedFlashGate (Real.exp (-c * Δ^2))).map (flashSymbol Δ)) :=
    Kernel.IsMarkovKernel.map _ (flashSymbol_measurable Δ)
  unfold nestedFlashInputJoint
  infer_instance

/-- The physical marginal is the outer flash law, including both atom masses. -/
theorem nestedFlashInputJoint_snd (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (nestedFlashInputJoint b c Δ).snd =
      (flashBinaryLaw (Real.exp (-(b + c) * Δ^2))).map (flashSymbol Δ) := by
  let q := Real.exp (-b * Δ^2)
  let r := Real.exp (-c * Δ^2)
  let : IsProbabilityMeasure (flashBinaryLaw q) :=
    flashBinaryLaw_probability _ (Real.exp_nonneg _) (flashProbability_le_one hb)
  let : IsMarkovKernel (nestedFlashGate r) :=
    nestedFlashGate_markov (Real.exp_nonneg _) (flashProbability_le_one hc)
  let : IsMarkovKernel ((nestedFlashGate r).map (flashSymbol Δ)) :=
    Kernel.IsMarkovKernel.map _ (flashSymbol_measurable Δ)
  change (flashBinaryLaw q ⊗ₘ (nestedFlashGate r).map (flashSymbol Δ)).snd = _
  rw [Measure.snd_compProd, ← Kernel.deterministic_comp_eq_map (flashSymbol_measurable Δ),
    ← Measure.comp_assoc, nestedFlashGate_bind q r (Real.exp_nonneg _)
      (flashProbability_le_one hb) (Real.exp_nonneg _) (flashProbability_le_one hc)
      (by rw [show q*r = _ from flashProbability_mul b c Δ]; exact flashProbability_le_one (add_nonneg hb hc)),
    show q*r = _ from flashProbability_mul b c Δ,
    Measure.deterministic_comp_eq_map]

private theorem nestedFlashInputJoint_snd_atoms (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (nestedFlashInputJoint b c Δ).snd =
      ENNReal.ofReal (1 - Real.exp (-(b + c) * Δ^2)) • Measure.dirac (0 : ℂ) +
      ENNReal.ofReal (Real.exp (-(b + c) * Δ^2)) • Measure.dirac (Δ : ℂ) := by
  have hm := flashSymbol_measurable Δ
  rw [nestedFlashInputJoint_snd b c Δ hb hc, flashBinaryLaw, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, Measure.map_dirac' hm] <;> rfl

theorem nestedFlashInputJoint_power (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Integrable (fun x => ‖x‖ ^ 2) (nestedFlashInputJoint b c Δ).snd ∧
      (∫ x, ‖x‖ ^ 2 ∂(nestedFlashInputJoint b c Δ).snd) =
        Δ^2 * Real.exp (-(b+c) * Δ^2) := by
  constructor
  · rw [nestedFlashInputJoint_snd_atoms b c Δ hb hc]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · have he : (nestedFlashInputJoint b c Δ).snd = (flashCircularJoint (b + c) Δ 0).fst := by
      rw [nestedFlashInputJoint_snd_atoms b c Δ hb hc, flashCircularJoint_fst]
    rw [he, flashCircularJoint_input_power]

private noncomputable def fadingBinaryReceiver (μ : Measure ℂ) (Δ : ℝ) :
    Kernel Bool CoherentOutput :=
  (fadingReceiverKernel μ).comap (flashSymbol Δ) (flashSymbol_measurable Δ)

private instance (μ : Measure ℂ) [IsProbabilityMeasure μ] (Δ : ℝ) :
    IsMarkovKernel (fadingBinaryReceiver μ Δ) := by
  unfold fadingBinaryReceiver
  infer_instance

private theorem fadingNestedFlash_eq_binary (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (b c Δ : ℝ) (hc : 0 ≤ c) :
    fadingAuxiliaryInformation μ (nestedFlashInputJoint b c Δ) =
      jointInformation (flashBinaryLaw (Real.exp (-b * Δ^2)) ⊗ₘ
        ((fadingBinaryReceiver μ Δ) ∘ₖ nestedFlashGate (Real.exp (-c * Δ^2)))) := by
  let r := Real.exp (-c * Δ^2)
  let : IsMarkovKernel (nestedFlashGate r) :=
    nestedFlashGate_markov (Real.exp_nonneg _) (flashProbability_le_one hc)
  let : IsMarkovKernel ((nestedFlashGate r).map (flashSymbol Δ)) :=
    Kernel.IsMarkovKernel.map _ (flashSymbol_measurable Δ)
  unfold fadingAuxiliaryInformation nestedFlashInputJoint
  rw [Measure.parallelComp_comp_compProd,
    ← Kernel.deterministic_comp_eq_map (flashSymbol_measurable Δ),
    ← Kernel.comp_assoc, Kernel.comp_deterministic_eq_comap]
  rfl

private theorem jointInformation_auxMap_le {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (J : Measure (A × Y)) [IsFiniteMeasure J] (f : A → B) (hf : Measurable f) :
    jointInformation (J.map (Prod.map f id)) ≤ jointInformation J := by
  have hm : Measurable (Prod.map f (id : Y → Y)) := hf.prodMap measurable_id
  have hfst : (J.map (Prod.map f id)).fst = J.fst.map f := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hm, Measure.map_map hf measurable_fst]
    rfl
  have hsnd : (J.map (Prod.map f id)).snd = J.snd := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hm]
    rfl
  have hprod := Measure.map_prod_map J.fst J.snd hf (measurable_id : Measurable (id : Y → Y))
  rw [Measure.map_id] at hprod
  rw [jointInformation, jointInformation, hfst, hsnd, hprod]
  exact klDiv_map_le _ _ hm

private theorem flash_auxMap_information (J : Measure (Bool × CoherentOutput))
    [IsFiniteMeasure J] (Δ : ℝ) (hΔ : 0 < Δ) :
    jointInformation (J.map (Prod.map (flashSymbol Δ) id)) = jointInformation J := by
  let g : ℂ → Bool := fun x => decide (x ≠ 0)
  have hg : Measurable g := by
    apply measurable_to_bool
    rw [show g ⁻¹' {true} = ({0} : Set ℂ)ᶜ by ext x; simp [g]]
    exact (measurableSet_singleton _).compl
  have hinv : Function.LeftInverse g (flashSymbol Δ) := by
    intro b
    cases b
    · simp [g, flashSymbol]
    · simp [g, flashSymbol, hΔ.ne']
  refine le_antisymm (jointInformation_auxMap_le J _ (flashSymbol_measurable Δ)) ?_
  have hd := jointInformation_auxMap_le (J.map (Prod.map (flashSymbol Δ) id)) g hg
  rw [Measure.map_map (hg.prodMap measurable_id) ((flashSymbol_measurable Δ).prodMap measurable_id)] at hd
  have he : (Prod.map g (id : CoherentOutput → CoherentOutput)) ∘ Prod.map (flashSymbol Δ) id = id :=
    funext fun p => Prod.ext (hinv p.1) rfl
  rwa [he, Measure.map_id] at hd

private theorem fadingFlash_eq_binary (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (a Δ : ℝ) (ha : 0 ≤ a) (hΔ : 0 < Δ) :
    fadingAuxiliaryInformation μ (flashInputJoint a Δ) =
      jointInformation (flashBinaryLaw (Real.exp (-a * Δ^2)) ⊗ₘ fadingBinaryReceiver μ Δ) := by
  let B := flashBinaryLaw (Real.exp (-a * Δ^2))
  let : IsProbabilityMeasure B :=
    flashBinaryLaw_probability _ (Real.exp_nonneg _) (flashProbability_le_one ha)
  let D := Kernel.deterministic (flashSymbol Δ) (flashSymbol_measurable Δ)
  let W := fadingReceiverKernel μ
  let K := fadingBinaryReceiver μ Δ
  have hK : W ∘ₖ D = K := Kernel.comp_deterministic_eq_comap W (flashSymbol_measurable Δ)
  have hD (ν : Measure (Bool × CoherentOutput)) :
      (D ∥ₖ (Kernel.id : Kernel CoherentOutput CoherentOutput)) ∘ₘ ν =
        ν.map (Prod.map (flashSymbol Δ) id) := by
    unfold D
    rw [Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Measure.deterministic_comp_eq_map]
  have hJ : flashInputJoint a Δ = (D ∥ₖ D) ∘ₘ (B ⊗ₘ (Kernel.id : Kernel Bool Bool)) := by
    have hdiag : Measurable (fun x : Bool => (x, id x)) := measurable_id.prodMk measurable_id
    unfold D flashInputJoint
    rw [Kernel.id, Measure.compProd_deterministic, Kernel.deterministic_parallelComp_deterministic,
      Measure.deterministic_comp_eq_map,
      Measure.map_map ((flashSymbol_measurable Δ).prodMap (flashSymbol_measurable Δ)) hdiag] <;> rfl
  have hcomp :
      (((Kernel.id : Kernel ℂ ℂ) ∥ₖ W) ∘ₘ flashInputJoint a Δ) =
        (B ⊗ₘ K).map (Prod.map (flashSymbol Δ) id) := by
    calc
      _ = (D ∥ₖ K) ∘ₘ (B ⊗ₘ (Kernel.id : Kernel Bool Bool)) := by
        rw [hJ, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, hK]
      _ = (D ∥ₖ (Kernel.id : Kernel CoherentOutput CoherentOutput)) ∘ₘ
          (((Kernel.id : Kernel Bool Bool) ∥ₖ K) ∘ₘ (B ⊗ₘ (Kernel.id : Kernel Bool Bool))) := by
        rw [Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]
      _ = _ := by
        rw [Measure.parallelComp_comp_compProd, Kernel.comp_id]
        exact hD _
  change jointInformation (((Kernel.id : Kernel ℂ ℂ) ∥ₖ W) ∘ₘ flashInputJoint a Δ) = _
  rw [hcomp, flash_auxMap_information _ Δ hΔ]

/-- The chain rule for the actual coherent joint gain/output observation. -/
theorem fadingNestedFlash_chain (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hΔ : 0 < Δ) :
    fadingAuxiliaryInformation μ (flashInputJoint (b + c) Δ) =
      fadingAuxiliaryInformation μ (nestedFlashInputJoint b c Δ) +
        ENNReal.ofReal (Real.exp (-b * Δ^2)) * fadingAuxiliaryInformation μ (flashInputJoint c Δ) := by
  rw [fadingFlash_eq_binary μ (b + c) Δ (add_nonneg hb hc) hΔ,
    fadingFlash_eq_binary μ c Δ hc hΔ, fadingNestedFlash_eq_binary μ b c Δ hc,
    ← flashProbability_mul]
  exact nestedFlash_binary_chain _ _ (Real.exp_nonneg _) (flashProbability_le_one hb)
    (Real.exp_nonneg _) (flashProbability_le_one hc) _

end Coherent

/-- The normalized coherent nested-flash information is the difference of the two
normalized single-flash integrals. Both informations used in the subtraction are finite. -/
theorem fadingNestedFlash_normalized_eq_difference (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (b c Δ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hΔ : 1 ≤ Δ)
    (haε : Real.exp (-(b + c) * Δ^2) ≤ 1/2)
    (hcε : Real.exp (-c * Δ^2) ≤ 1/2) :
    fadingAuxiliaryInformation μ (nestedFlashInputJoint b c Δ) ≠ ∞ ∧
    (fadingAuxiliaryInformation μ (nestedFlashInputJoint b c Δ)).toReal /
        (Δ^2 * Real.exp (-(b + c) * Δ^2)) =
      (∫ s, normalizedFlash (b + c) Δ s ∂μ.map (fun h => ‖h‖ ^ 2)) -
        (∫ s, normalizedFlash c Δ s ∂μ.map (fun h => ‖h‖ ^ 2)) := by
  let q := Real.exp (-b * Δ^2)
  let I := fadingAuxiliaryInformation μ (nestedFlashInputJoint b c Δ)
  let Fₐ := fadingAuxiliaryInformation μ (flashInputJoint (b+c) Δ)
  let Fc := fadingAuxiliaryInformation μ (flashInputJoint c Δ)
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hchain : Fₐ = I + ENNReal.ofReal q * Fc := fadingNestedFlash_chain μ b c Δ hb hc hΔ0
  have ha := fadingFlash_normalized_eq_integral μ (b+c) Δ hΔ haε
  have hi := fadingFlash_normalized_eq_integral μ c Δ hΔ hcε
  have hI : I ≠ ∞ := ne_top_of_le_ne_top ha.1 (by
    change I ≤ Fₐ
    rw [hchain]
    exact le_self_add)
  have hprod : ENNReal.ofReal q * Fc ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.1
  have hr := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hI hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hr
  refine ⟨hI, ?_⟩
  rw [← ha.2, ← hi.2]
  change I.toReal / (Δ ^ 2 * Real.exp (-(b + c) * Δ^2)) = _
  rw [show I.toReal = Fₐ.toReal - q * Fc.toReal by linarith,
    sub_div]
  congr 1
  rw [← flashProbability_mul b c Δ, show Δ^2 * (q * Real.exp (-c * Δ^2)) =
      q * (Δ^2 * Real.exp (-c * Δ^2)) by ring]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

private theorem squaredGainLaw_probability (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun h => ‖h‖ ^ 2)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem squaredGainLaw_nonneg (μ : Measure ℂ) :
    ∀ᵐ s ∂μ.map (fun h => ‖h‖ ^ 2), 0 ≤ s :=
  (ae_map_iff ((by fun_prop : Measurable (fun h : ℂ => ‖h‖ ^ 2)).aemeasurable)
    measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)

/-- Positive-power less-noisiness for binary auxiliaries implies the integrated
nested truncation comparisons for every positive threshold and width. -/
theorem nestedFlash_truncationDifference_order (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (P : ℝ) (hP : 0 < P)
    (hln : ∀ (ρ : Measure (Bool × ℂ)) [IsProbabilityMeasure ρ],
      Integrable (fun x => ‖x‖ ^ 2) ρ.snd → (∫ x, ‖x‖ ^ 2 ∂ρ.snd) ≤ P →
      fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ)
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    ((∫ s, min s (b+c) ∂μ₂.map (fun h => ‖h‖ ^ 2)) -
      (∫ s, min s c ∂μ₂.map (fun h => ‖h‖ ^ 2))) ≤
    ((∫ s, min s (b+c) ∂μ₁.map (fun h => ‖h‖ ^ 2)) -
      (∫ s, min s c ∂μ₁.map (fun h => ‖h‖ ^ 2))) := by
  have ha : 0 < b+c := add_pos hb hc
  have hlim (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℝ) (hpos : 0 < a) :
      Tendsto (fun Δ => ∫ s, normalizedFlash a Δ s ∂μ.map (fun h => ‖h‖ ^ 2))
        atTop (𝓝 (∫ s, min s a ∂μ.map (fun h => ‖h‖ ^ 2))) := by
    let : IsProbabilityMeasure (μ.map (fun h => ‖h‖ ^ 2)) := squaredGainLaw_probability μ
    exact integral_normalizedFlash_tendsto _ (squaredGainLaw_nonneg μ) a hpos
  refine le_of_tendsto_of_tendsto ((hlim μ₂ _ ha).sub (hlim μ₂ _ hc))
    ((hlim μ₁ _ ha).sub (hlim μ₁ _ hc)) ?_
  filter_upwards [flash_eventually (b+c) ha, flash_eventually c hc,
    (flashInputPower_tendsto (b+c) ha).eventually_lt_const hP] with Δ hΔa hΔc hp
  let ρ := nestedFlashInputJoint b c Δ
  let : IsProbabilityMeasure ρ := nestedFlashInputJoint_probability b c Δ hb.le hc.le
  have hpow := nestedFlashInputJoint_power b c Δ hb.le hc.le
  have hbound : (∫ x, ‖x‖ ^ 2 ∂ρ.snd) ≤ P := by
    change (∫ x, ‖x‖ ^ 2 ∂(nestedFlashInputJoint b c Δ).snd) ≤ P
    rw [hpow.2]
    exact hp.le
  have hle := hln ρ hpow.1 hbound
  have h₂ := fadingNestedFlash_normalized_eq_difference μ₂ b c Δ hb.le hc.le hΔa.1 hΔa.2 hΔc.2
  have h₁ := fadingNestedFlash_normalized_eq_difference μ₁ b c Δ hb.le hc.le hΔa.1 hΔa.2 hΔc.2
  change ((∫ s, normalizedFlash (b+c) Δ s ∂μ₂.map (fun h => ‖h‖ ^ 2)) -
    (∫ s, normalizedFlash c Δ s ∂μ₂.map (fun h => ‖h‖ ^ 2))) ≤ _
  rw [← h₂.2, ← h₁.2]
  exact div_le_div_of_nonneg_right ((ENNReal.toReal_le_toReal h₂.1 h₁.1).mpr hle) (by positivity)

private theorem integrable_squaredGain_min (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun s => min s a) (μ.map (fun h => ‖h‖ ^ 2)) := by
  let : IsProbabilityMeasure (μ.map (fun h => ‖h‖ ^ 2)) := squaredGainLaw_probability μ
  refine (integrable_const a).mono' ((by fun_prop : Measurable (fun s : ℝ => min s a)).aestronglyMeasurable) ?_
  filter_upwards [squaredGainLaw_nonneg μ] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hs ha)]
  exact min_le_right _ _

/-- The comparison of the actual nested-flash limit ramps required in the
less-noisy-to-survival-order converse. -/
theorem nestedFlash_ramp_order (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (P : ℝ) (hP : 0 < P)
    (hln : ∀ (ρ : Measure (Bool × ℂ)) [IsProbabilityMeasure ρ],
      Integrable (fun x => ‖x‖ ^ 2) ρ.snd → (∫ x, ‖x‖ ^ 2 ∂ρ.snd) ≤ P →
      fadingAuxiliaryInformation μ₂ ρ ≤ fadingAuxiliaryInformation μ₁ ρ)
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    (∫ s, (min s (c+b) - min s c)/b ∂μ₂.map (fun h => ‖h‖ ^ 2)) ≤
      ∫ s, (min s (c+b) - min s c)/b ∂μ₁.map (fun h => ‖h‖ ^ 2) := by
  rw [integral_div, integral_div,
    integral_sub (integrable_squaredGain_min μ₂ _ (add_nonneg hc.le hb.le))
      (integrable_squaredGain_min μ₂ _ hc.le),
    integral_sub (integrable_squaredGain_min μ₁ _ (add_nonneg hc.le hb.le))
      (integrable_squaredGain_min μ₁ _ hc.le)]
  simpa only [add_comm c b] using
    div_le_div_of_nonneg_right (nestedFlash_truncationDifference_order μ₁ μ₂ P hP hln c b hc hb) hb.le

end InfoTheory.PaperProofs.FadingBcStochasticOrders
