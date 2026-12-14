import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashMeasures
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The circular complex Gaussian observation in the flash bound. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "E" => Complex.measurableEquivRealProd

private theorem stdGaussian_map_parts :
    (stdGaussian ℂ).map E = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ i, x i • Complex.orthonormalBasisOneI i
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  change ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map f).map E = _
  rw [Measure.map_map (E).measurable hf]
  have h : (E ∘ f) = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) := by
    funext x
    simp [f, Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI]
  rw [h]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq

/-- The centered noise has two independent real Gaussian coordinates. -/
theorem circularNoise_map_parts : circularNoise.map E = halfNormal.prod halfNormal := by
  let c : ℝ := Real.sqrt (1 / 2)
  have hc : c^2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map (c * ·) (c * ·)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hcp : (E : ℂ → ℝ × ℝ) ∘ (c • ·) = f ∘ E := by
    funext z
    simp [f, Complex.measurableEquivRealProd_apply]
  have hscaled : (gaussianReal 0 1).map (c * ·) = halfNormal := by
    rw [gaussianReal_map_const_mul, halfNormal, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hc
  unfold circularNoise
  change ((stdGaussian ℂ).map (c • ·)).map E = _
  rw [Measure.map_map (E).measurable (by fun_prop), hcp, ← Measure.map_map hf (E).measurable,
    stdGaussian_map_parts]
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map (c * ·) (c * ·)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hscaled]

/-- A binary channel with real-valued signal offsets and circular Gaussian noise. -/
noncomputable def binaryCircularKernel (m : ℝ) : Kernel Bool ℂ :=
  Kernel.ofFunOfCountable fun b => circularNoise.map (fun z => ((if b then m else 0 : ℝ) : ℂ) + z)

instance (m : ℝ) : IsMarkovKernel (binaryCircularKernel m) := by
  constructor
  intro b
  change IsProbabilityMeasure (circularNoise.map (fun z => ((if b then m else 0 : ℝ) : ℂ) + z))
  have h : IsProbabilityMeasure circularNoise := by
    unfold circularNoise
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr h

theorem binaryCircularKernel_map_parts (m : ℝ) (b : Bool) :
    (binaryCircularKernel m b).map E = (binaryGaussianKernel m b).prod halfNormal := by
  let u : ℝ := if b then m else 0
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map (u + ·) id
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hcp : (E : ℂ → ℝ × ℝ) ∘ (fun z => (u : ℂ) + z) = f ∘ E := by
    funext z
    simp [f]
  change (circularNoise.map (fun z => (u : ℂ) + z)).map E = (gaussianReal u (1/2)).prod halfNormal
  rw [Measure.map_map (E).measurable (by fun_prop), hcp, ← Measure.map_map hf (E).measurable,
    circularNoise_map_parts]
  change (halfNormal.prod halfNormal).map (Prod.map (u + ·) id) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [halfNormal, gaussianReal_map_const_add, zero_add]

private theorem flashOutput_circular_map_parts (m ε : ℝ) :
    (flashOutput ε (binaryCircularKernel m)).map E = (binaryGaussianOutput m ε).prod halfNormal := by
  unfold flashOutput binaryGaussianOutput
  rw [Measure.map_add _ _ (E).measurable, Measure.map_smul _ (E).measurable.aemeasurable,
    Measure.map_smul _ (E).measurable.aemeasurable,
    binaryCircularKernel_map_parts, binaryCircularKernel_map_parts,
    Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
  rfl

private theorem klDiv_map_equiv' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hi := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at hi

private theorem circularGaussian_row_kl_eq (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) :
    klDiv (binaryCircularKernel m b) (flashOutput ε (binaryCircularKernel m)) =
      klDiv (binaryGaussianKernel m b) (binaryGaussianOutput m ε) := by
  have hp : IsProbabilityMeasure (flashOutput ε (binaryCircularKernel m)) := by
    constructor
    simp [flashOutput, add_apply, smul_apply, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
  have hq : IsProbabilityMeasure (binaryGaussianOutput m ε) := by
    constructor
    simp [binaryGaussianOutput, add_apply, smul_apply, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
  rw [← klDiv_map_equiv' _ _ E, binaryCircularKernel_map_parts, flashOutput_circular_map_parts,
    ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- The imaginary coordinate contributes no mutual information because the
two Gaussian rows contain the same independent imaginary noise. -/
theorem flashGaussian_circularInformation_eq_real (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    jointInformation (flashBinaryLaw ε ⊗ₘ binaryCircularKernel m) =
      jointInformation (flashBinaryLaw ε ⊗ₘ binaryGaussianKernel m) := by
  rw [flashBinary_jointInformation ε hε0 hε1, flashBinary_jointInformation ε hε0 hε1,
    circularGaussian_row_kl_eq m ε hε0 hε1, circularGaussian_row_kl_eq m ε hε0 hε1]
  rfl

private theorem jointInformation_map_fst_le {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] (f : A → B) (hf : Measurable f) :
    jointInformation (ρ.map (Prod.map f id)) ≤ jointInformation ρ := by
  have hm : Measurable (Prod.map f (id : Y → Y)) := hf.prodMap measurable_id
  have hfst : (ρ.map (Prod.map f id)).fst = ρ.fst.map f := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hm, Measure.map_map hf measurable_fst]
    rfl
  have hsnd : (ρ.map (Prod.map f id)).snd = ρ.snd := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hm]
    rfl
  have hprod := Measure.map_prod_map ρ.fst ρ.snd hf (measurable_id : Measurable (id : Y → Y))
  rw [Measure.map_id] at hprod
  rw [jointInformation, jointInformation, hfst, hsnd, hprod]
  exact klDiv_map_le _ _ hm

private theorem jointInformation_map_fst_eq {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] (f : A → B) (g : B → A)
    (hf : Measurable f) (hg : Measurable g) (hgf : Function.LeftInverse g f) :
    jointInformation (ρ.map (Prod.map f id)) = jointInformation ρ := by
  refine le_antisymm (jointInformation_map_fst_le ρ f hf) ?_
  have hm := jointInformation_map_fst_le (ρ.map (Prod.map f id)) g hg
  rw [Measure.map_map (hg.prodMap measurable_id) (hf.prodMap measurable_id)] at hm
  have he : (Prod.map g (id : Y → Y)) ∘ Prod.map f id = id := by
    funext p
    exact Prod.ext (hgf p.1) rfl
  rw [he, Measure.map_id] at hm
  exact hm

/-- The physical symbol, as a function of the Bernoulli label. -/
noncomputable def flashSymbol (Δ : ℝ) (b : Bool) : ℂ := if b then (Δ : ℂ) else 0

/-- The joint law of the complex input and the noisy observation. The word
label is mapped injectively to the two physical signal values. -/
noncomputable def flashCircularJoint (a Δ s : ℝ) : Measure (ℂ × ℂ) :=
  (flashBinaryLaw (Real.exp (-a * Δ^2)) ⊗ₘ binaryCircularKernel (Real.sqrt s * Δ)).map
    (Prod.map (flashSymbol Δ) id)

theorem flashCircularJoint_fst (a Δ s : ℝ) :
    (flashCircularJoint a Δ s).fst =
      ENNReal.ofReal (1 - Real.exp (-a * Δ^2)) • Measure.dirac (0 : ℂ) +
        ENNReal.ofReal (Real.exp (-a * Δ^2)) • Measure.dirac (Δ : ℂ) := by
  have hf : Measurable (flashSymbol Δ) := measurable_of_countable _
  unfold flashCircularJoint Measure.fst
  rw [Measure.map_map measurable_fst (hf.prodMap measurable_id)]
  rw [show Prod.fst ∘ Prod.map (flashSymbol Δ) (id : ℂ → ℂ) = flashSymbol Δ ∘ Prod.fst from rfl]
  rw [← Measure.map_map hf measurable_fst]
  change ((flashBinaryLaw (Real.exp (-a * Δ^2)) ⊗ₘ binaryCircularKernel (Real.sqrt s * Δ)).fst).map (flashSymbol Δ) = _
  rw [Measure.fst_compProd, flashBinaryLaw, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, Measure.map_dirac' hf]
  rfl

/-- Independent circular noise followed by the physical channel gives the
same joint law as the conditional Gaussian rows. -/
theorem flashCircularJoint_eq_map (a Δ s : ℝ) :
    flashCircularJoint a Δ s =
      ((flashBinaryLaw (Real.exp (-a * Δ^2))).prod circularNoise).map
        (fun p => (flashSymbol Δ p.1, (Real.sqrt s : ℂ) * flashSymbol Δ p.1 + p.2)) := by
  let μ := flashBinaryLaw (Real.exp (-a * Δ^2))
  let m := Real.sqrt s * Δ
  let f : Bool × ℂ → Bool × ℂ := fun p => (p.1, flashSymbol m p.1 + p.2)
  have hμ : IsFiniteMeasure μ := by
    constructor
    simp [μ, flashBinaryLaw, add_apply, smul_apply, ENNReal.add_lt_top]
  have hn : IsProbabilityMeasure circularNoise := by
    unfold circularNoise
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hf : Measurable f := by
    have h : Measurable (flashSymbol m) := measurable_of_countable _
    exact measurable_fst.prodMk ((h.comp measurable_fst).add measurable_snd)
  have ht : μ ⊗ₘ binaryCircularKernel m = (μ.prod circularNoise).map f := by
    ext S hS
    rw [Measure.compProd_apply hS, Measure.map_apply hf hS, Measure.prod_apply (hf hS)]
    apply lintegral_congr_ae
    filter_upwards with b
    change (circularNoise.map (fun z => ((if b then m else 0 : ℝ) : ℂ) + z))
        (Prod.mk b ⁻¹' S) = _
    rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
    congr 1
    ext z
    cases b <;> rfl
  have hmap : Measurable (Prod.map (flashSymbol Δ) (id : ℂ → ℂ)) :=
    (measurable_of_countable _).prodMap measurable_id
  change (μ ⊗ₘ binaryCircularKernel m).map _ = _
  rw [ht, Measure.map_map hmap hf]
  congr 1
  funext p
  obtain ⟨b, z⟩ := p
  cases b <;> simp [f, m, flashSymbol]

private theorem flashCircularInformation_eq_real (a Δ s : ℝ) (hΔ : 0 < Δ)
    (hε : Real.exp (-a * Δ^2) ≤ 1) :
    jointInformation (flashCircularJoint a Δ s) =
      jointInformation (flashBinaryLaw (Real.exp (-a * Δ^2)) ⊗ₘ
        binaryGaussianKernel (Real.sqrt s * Δ)) := by
  let ε := Real.exp (-a * Δ^2)
  have hε0 : 0 ≤ ε := Real.exp_nonneg _
  let : IsProbabilityMeasure (flashBinaryLaw ε) := flashBinaryLaw_probability ε hε0 hε
  let g := fun z : ℂ => if z = (Δ : ℂ) then true else false
  have hg : Measurable g := Measurable.ite (measurableSet_singleton (Δ : ℂ))
    measurable_const measurable_const
  have hgf : Function.LeftInverse g (flashSymbol Δ) := by
    intro b
    cases b
    · have hn : (0 : ℂ) ≠ (Δ : ℂ) := by exact_mod_cast hΔ.ne
      simp [g, flashSymbol, hn]
    · simp [g, flashSymbol]
  rw [flashCircularJoint, jointInformation_map_fst_eq _ _ g (measurable_of_countable _) hg hgf,
    flashGaussian_circularInformation_eq_real _ ε hε0 hε]

theorem flashCircularInformation_ne_top (a Δ s : ℝ) (hΔ : 0 < Δ)
    (hε : Real.exp (-a * Δ^2) < 1) : jointInformation (flashCircularJoint a Δ s) ≠ ∞ := by
  rw [flashCircularInformation_eq_real a Δ s hΔ hε.le]
  exact binaryGaussian_jointInformation_ne_top _ _ (Real.exp_nonneg _) hε

/-- Lemma 2 for the actual complex signal and circular Gaussian observation. -/
theorem flashCircularInformation_bound (a Δ s : ℝ) (_ha : 0 < a)
    (hΔ : 0 < Δ) (hs : 0 ≤ s) (hε : Real.exp (-a * Δ^2) ≤ 1 / 2) :
    |(jointInformation (flashCircularJoint a Δ s)).toReal /
        (Δ^2 * Real.exp (-a * Δ^2)) - min s a| ≤
      2 * Real.sqrt s / (Real.sqrt Real.pi * Δ) + (1 + Real.log 2) / Δ^2 := by
  rw [flashCircularInformation_eq_real a Δ s hΔ (hε.trans (by norm_num)),
    flashGaussian_realInformation_eq a Δ s hs hε]
  exact flashGaussianLogIntegrals_bound a Δ s hΔ hs hε

end InfoTheory.PaperProofs.FadingBcStochasticOrders
