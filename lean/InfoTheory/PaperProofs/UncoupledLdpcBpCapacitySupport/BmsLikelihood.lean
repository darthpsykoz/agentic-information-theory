import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsMixtures
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Sufficiency of the extended real log-likelihood ratio on BMS output laws. -/

open MeasureTheory ProbabilityTheory ENNReal Filter
open scoped BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Apply a measurable statistic to each of the two conditional output laws. -/
noncomputable def mapStatistic (a : BinaryObservation Y) (f : Y → Z) (hf : Measurable f) :
    BinaryObservation Z where
  plus := a.plus.map f
  minus := a.minus.map f
  plus_probability := ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  minus_probability := ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- The extended log of the ratio of the two fair-output densities. -/
noncomputable def logLikelihood (a : BinaryObservation Y) (y : Y) : EReal :=
  ENNReal.log (a.plusDensity y / a.minusDensity y)

theorem measurable_logLikelihood (a : BinaryObservation Y) : Measurable a.logLikelihood :=
  (a.measurable_plusDensity.div a.measurable_minusDensity).ennreal_log

/-- Output channel consisting only of the extended-real likelihood ratio. -/
noncomputable def likelihoodObservation (a : BinaryObservation Y) : BinaryObservation EReal :=
  a.mapStatistic a.logLikelihood a.measurable_logLikelihood

private noncomputable def plusFromLog (l : EReal) : ℝ≥0∞ :=
  if l = ⊤ then 2 else 2 * EReal.exp l / (1 + EReal.exp l)

private noncomputable def minusFromLog (l : EReal) : ℝ≥0∞ :=
  2 / (1 + EReal.exp l)

private theorem measurable_plusFromLog : Measurable plusFromLog := by
  unfold plusFromLog
  exact Measurable.ite (measurableSet_singleton (⊤ : EReal)) measurable_const (by fun_prop)

private theorem measurable_minusFromLog : Measurable minusFromLog := by
  unfold minusFromLog
  fun_prop

private theorem fromLog_eq {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) (hs : p + q = 2) :
    plusFromLog (ENNReal.log (p / q)) = p ∧ minusFromLog (ENNReal.log (p / q)) = q := by
  by_cases hq₀ : q = 0
  · have hp₂ : p = 2 := by simpa only [hq₀, add_zero] using hs
    simp [hp₂, hq₀, plusFromLog, minusFromLog, ENNReal.div_eq_top]
  · have hFin : p / q ≠ ∞ := by simp [ENNReal.div_eq_top, hp, hq₀]
    have hden : 1 + p / q = 2 / q := by
      rw [← hs, ENNReal.add_div, ENNReal.div_self hq₀ hq, add_comm]
    have hd₀ : 2 / q ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hq]
    have hd₁ : 2 / q ≠ ∞ := by simp [ENNReal.div_eq_top, hq₀]
    constructor
    · rw [plusFromLog, ite_eq_right (mt ENNReal.log_eq_top_iff.mp hFin), ENNReal.exp_log, hden]
      symm
      apply (ENNReal.eq_div_iff hd₀ hd₁).mpr
      simp only [div_eq_mul_inv]
      ac_rfl
    · rw [minusFromLog, ENNReal.exp_log, hden]
      symm
      apply (ENNReal.eq_div_iff hd₀ hd₁).mpr
      exact ENNReal.div_mul_cancel hq₀ hq

/-- The two likelihood densities are functions of the scalar LLR. -/
theorem density_eq_fromLog (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw,
      plusFromLog (a.logLikelihood y) = a.plusDensity y ∧
      minusFromLog (a.logLikelihood y) = a.minusDensity y := by
  filter_upwards [a.density_add, a.plusDensity_ne_top, a.minusDensity_ne_top] with y h hp hq
  exact fromLog_eq hp hq h

private theorem map_withDensity_comp (μ : Measure Y) {f : Y → Z} (hf : Measurable f)
    {g : Z → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private theorem map_withDensity_graph (μ : Measure Y) {f : Y → Z} (hf : Measurable f)
    {g : Z → ℝ≥0∞} (hg : Measurable g) :
    (μ.map (fun y => (f y, y))).withDensity (fun z => g z.1) =
      (μ.withDensity (g ∘ f)).map (fun y => (f y, y)) :=
  (map_withDensity_comp μ (hf.prodMk measurable_id) (hg.comp measurable_fst)).symm

private theorem withDensity_compProd_of_condDistrib [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → Z} (hf : Measurable f)
    {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ((μ.map f).withDensity g) ⊗ₘ condDistrib id f μ =
      (μ.withDensity (g ∘ f)).map (fun y => (f y, y)) := by
  rw [Measure.withDensity_compProd hg,
    compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
  exact map_withDensity_graph μ hf hg

private theorem map_graph_eq_compProd [StandardBorelSpace Y] [Nonempty Y]
    (a : BinaryObservation Y) (f : Y → Z) (hf : Measurable f)
    (gPlus gMinus : Z → ℝ≥0∞) (hgPlus : Measurable gPlus) (hgMinus : Measurable gMinus)
    (hp : a.plusDensity =ᵐ[a.outputLaw] gPlus ∘ f) (hm : a.minusDensity =ᵐ[a.outputLaw] gMinus ∘ f) :
    let κ := condDistrib id f a.outputLaw
    (a.plus.map f) ⊗ₘ κ = a.plus.map (fun y => (f y, y)) ∧
    (a.minus.map f) ⊗ₘ κ = a.minus.map (fun y => (f y, y)) := by
  intro κ
  have hp' : a.outputLaw.withDensity (gPlus ∘ f) = a.plus :=
    (withDensity_congr_ae hp.symm).trans a.withDensity_plusDensity
  have hm' : a.outputLaw.withDensity (gMinus ∘ f) = a.minus :=
    (withDensity_congr_ae hm.symm).trans a.withDensity_minusDensity
  constructor
  · rw [← hp', map_withDensity_comp a.outputLaw hf hgPlus, withDensity_compProd_of_condDistrib _ hf hgPlus]
  · rw [← hm', map_withDensity_comp a.outputLaw hf hgMinus, withDensity_compProd_of_condDistrib _ hf hgMinus]

/-- Conditional on the LLR, the same Markov kernel reconstructs the original
output under either sign, including the infinite-likelihood cases. -/
theorem likelihood_common_conditionalKernel [StandardBorelSpace Y] (a : BinaryObservation Y) :
    ∃ κ : Kernel EReal Y, IsMarkovKernel κ ∧
      (a.plus.map a.logLikelihood) ⊗ₘ κ = a.plus.map (fun y => (a.logLikelihood y, y)) ∧
      (a.minus.map a.logLikelihood) ⊗ₘ κ = a.minus.map (fun y => (a.logLikelihood y, y)) := by
  let _ : Nonempty Y := nonempty_of_isProbabilityMeasure a.outputLaw
  exact ⟨condDistrib id a.logLikelihood a.outputLaw, inferInstance,
    map_graph_eq_compProd a a.logLikelihood a.measurable_logLikelihood plusFromLog minusFromLog
      measurable_plusFromLog measurable_minusFromLog
      (a.density_eq_fromLog.mono fun _ h => h.1.symm) (a.density_eq_fromLog.mono fun _ h => h.2.symm)⟩

/-- The original channel and its LLR are mutually physically degraded. -/
theorem likelihood_equivalent [StandardBorelSpace Y] (a : BinaryObservation Y) :
    a.DegradesTo a.likelihoodObservation ∧ a.likelihoodObservation.DegradesTo a := by
  constructor
  · exact ⟨Kernel.deterministic a.logLikelihood a.measurable_logLikelihood, inferInstance,
      Measure.deterministic_comp_eq_map _, Measure.deterministic_comp_eq_map _⟩
  · obtain ⟨κ, hk, hp, hm⟩ := likelihood_common_conditionalKernel a
    let _ : IsMarkovKernel κ := hk
    refine ⟨κ, hk, ?_, ?_⟩
    · change κ ∘ₘ (a.plus.map a.logLikelihood) = a.plus
      rw [← Measure.snd_compProd, hp]
      exact (Measure.snd_map_prodMk (μ := a.plus) a.measurable_logLikelihood measurable_id).trans Measure.map_id
    · change κ ∘ₘ (a.minus.map a.logLikelihood) = a.minus
      rw [← Measure.snd_compProd, hm]
      exact (Measure.snd_map_prodMk (μ := a.minus) a.measurable_logLikelihood measurable_id).trans Measure.map_id

/-- Physical degradation of the original channels gives physical degradation
of their sufficient scalar LLR observations. -/
theorem DegradesTo.likelihoodObservation [StandardBorelSpace Y] [StandardBorelSpace Z]
    {a : BinaryObservation Y} {b : BinaryObservation Z} (h : a.DegradesTo b) :
    a.likelihoodObservation.DegradesTo b.likelihoodObservation :=
  (likelihood_equivalent a).2.trans (h.trans (likelihood_equivalent b).1)

/-- Reflection acts on the scalar LLR of an output-symmetric observation. -/
theorem likelihoodObservation_outputSymmetric (a : BinaryObservation Y) (ha : a.IsOutputSymmetric) :
    a.likelihoodObservation.IsOutputSymmetric := by
  obtain ⟨f, hf⟩ := exists_mapEquiv_eq_swapInputs a ha
  have hpMap : a.plus.map f = a.minus := congrArg BinaryObservation.plus hf
  have hmMap : a.minus.map f = a.plus := congrArg BinaryObservation.minus hf
  have hOutMap : a.outputLaw.map f = a.outputLaw := by
    rw [← outputLaw_mapEquiv, hf, outputLaw_swapInputs]
  have hp := f.measurableEmbedding.rnDeriv_map a.plus a.outputLaw
  have hm := f.measurableEmbedding.rnDeriv_map a.minus a.outputLaw
  rw [hpMap, hOutMap] at hp
  rw [hmMap, hOutMap] at hm
  have hFlip : (fun y => a.logLikelihood (f y)) =ᵐ[a.outputLaw] fun y => -a.logLikelihood y := by
    filter_upwards [hp, hm, a.density_add, a.plusDensity_ne_top] with y hP hM hS hNe
    change a.minusDensity (f y) = a.plusDensity y at hP
    change a.plusDensity (f y) = a.minusDensity y at hM
    have hZero : a.minusDensity y ≠ 0 ∨ a.plusDensity y ≠ 0 := by
      by_contra! h
      simp [h.1, h.2] at hS
    unfold logLikelihood
    rw [hP, hM, ← ENNReal.inv_div (Or.inr hNe) hZero, ENNReal.log_inv]
  let e : EReal ≃ᵐ EReal := ⟨(show Function.Involutive (fun x : EReal => -x) from neg_neg).toPerm _,
    measurable_neg, measurable_neg⟩
  refine ⟨e, fun x => neg_neg x, ?_⟩
  change (a.minus.map a.logLikelihood).map (fun x => -x) = a.plus.map a.logLikelihood
  rw [Measure.map_map measurable_neg a.measurable_logLikelihood, ← hmMap,
    Measure.map_map a.measurable_logLikelihood f.measurable]
  exact Measure.map_congr (hFlip.filter_mono a.minus_absolutelyContinuous.ae_le).symm

section Mixtures

variable {I : Type*} {F : I → Type*} [∀ i, MeasurableSpace (F i)]

/-- A countable disjoint union of standard Borel output spaces is standard Borel. -/
private theorem standardBorel_sigma [Countable I] [∀ i, StandardBorelSpace (F i)] :
    StandardBorelSpace (Sigma F) := by
  letI (i : I) : TopologicalSpace (F i) := (upgradeStandardBorel (F i)).toTopologicalSpace
  let (i : I) : PolishSpace (F i) := (upgradeStandardBorel (F i)).toPolishSpace
  let (i : I) : BorelSpace (F i) := (upgradeStandardBorel (F i)).toBorelSpace
  refine ⟨inferInstance, ?_, inferInstance⟩
  constructor
  change (⨅ i, (inferInstance : MeasurableSpace (F i)).map (Sigma.mk i)) = borel (Sigma F)
  apply le_antisymm
  · intro s hs
    have hp (i : I) : MeasurableSet ((Sigma.mk i) ⁻¹' s : Set (F i)) :=
      (MeasurableSpace.measurableSet_iInf.mp hs) i
    letI : MeasurableSpace (Sigma F) := borel (Sigma F)
    let _ : BorelSpace (Sigma F) := ⟨rfl⟩
    have he : s = ⋃ i, (Sigma.mk i) '' ((Sigma.mk i) ⁻¹' s) := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.mpr ⟨x.1, ⟨x.2, hx, rfl⟩⟩
      · intro hx
        obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        exact hy
    rw [he]
    exact MeasurableSet.iUnion fun i => (Topology.IsOpenEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image.mpr (hp i)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.mpr
      (fun i => ((isOpen_sigma_iff.mp hs) i).measurableSet)

private theorem tag_common_conditionalKernel [MeasurableSpace I] [StandardBorelSpace (Sigma F)]
    (a : BinaryObservation (Sigma F)) :
    ∃ κ : Kernel EReal I, IsMarkovKernel κ ∧
      (a.plus.map a.logLikelihood) ⊗ₘ κ = a.plus.map (fun y => (a.logLikelihood y, y.1)) ∧
      (a.minus.map a.logLikelihood) ⊗ₘ κ = a.minus.map (fun y => (a.logLikelihood y, y.1)) := by
  have hTag : Measurable (Sigma.fst : Sigma F → I) :=
    measurable_from_branches fun _ => measurable_const
  obtain ⟨κ, hk, hp, hm⟩ := likelihood_common_conditionalKernel a
  let _ : IsMarkovKernel κ := hk
  have hMapped : IsMarkovKernel (κ.map Sigma.fst) :=
    ⟨fun x => ⟨by rw [Kernel.map_apply' κ hTag x MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hg : Measurable (fun y : Sigma F => (a.logLikelihood y, y)) :=
    a.measurable_logLikelihood.prodMk measurable_id
  refine ⟨κ.map Sigma.fst, hMapped, ?_, ?_⟩
  · rw [Measure.compProd_map hTag, hp]
    exact Measure.map_map (measurable_id.prodMap hTag) hg
  · rw [Measure.compProd_map hTag, hm]
    exact Measure.map_map (measurable_id.prodMap hTag) hg

/-- The branch of a finite BMS mixture has a common conditional law given
the LLR under both signs. This is the conditional independence of the branch
and input given the LLR in Lemma 1. -/
theorem mixture_likelihood_branch_independent [Fintype I] [MeasurableSpace I]
    [∀ i, StandardBorelSpace (F i)] (a : (i : I) → BinaryObservation (F i))
    (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    let b := mixture a w hw
    ∃ κ : Kernel EReal I, IsMarkovKernel κ ∧
      (b.plus.map b.logLikelihood) ⊗ₘ κ = b.plus.map (fun y => (b.logLikelihood y, y.1)) ∧
      (b.minus.map b.logLikelihood) ⊗ₘ κ = b.minus.map (fun y => (b.logLikelihood y, y.1)) := by
  intro b
  let _ : StandardBorelSpace (Sigma F) := standardBorel_sigma
  exact tag_common_conditionalKernel b

/-- For finite mixtures of standard Borel observations, the branch-revealed
output and its scalar LLR are equivalent. -/
theorem mixture_likelihood_equivalent [Fintype I] [∀ i, StandardBorelSpace (F i)]
    (a : (i : I) → BinaryObservation (F i)) (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    let b := mixture a w hw
    b.DegradesTo b.likelihoodObservation ∧ b.likelihoodObservation.DegradesTo b := by
  intro b
  let _ : StandardBorelSpace (Sigma F) := standardBorel_sigma
  exact likelihood_equivalent b

private theorem map_weighted_branches {X : Type*} [MeasurableSpace X]
    (w : I → ℝ≥0∞) (μ : (i : I) → Measure (F i)) {g : Sigma F → X} (hg : Measurable g) :
    (Measure.sum (fun i => w i • (μ i).map (Sigma.mk i))).map g =
      Measure.sum (fun i => w i • (μ i).map (g ∘ Sigma.mk i)) := by
  rw [Measure.map_sum hg.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_map hg (measurable_branch i)]

/-- The fair-output law of a channel statistic is the pushforward of the
original fair-output law. -/
theorem outputLaw_mapStatistic (a : BinaryObservation Y) (g : Y → Z) (hg : Measurable g) :
    (a.mapStatistic g hg).outputLaw = a.outputLaw.map g := by
  change (2 : ℝ≥0∞)⁻¹ • (a.plus.map g + a.minus.map g) =
    ((2 : ℝ≥0∞)⁻¹ • (a.plus + a.minus)).map g
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_add _ _ hg]

/-- The LLR distribution of a finite mixture is the convex combination of
the component laws, conditionally under both input signs and unconditionally. -/
theorem likelihoodObservation_mixture [Fintype I]
    (a : (i : I) → BinaryObservation (F i)) (w : I → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    let b := (mixture a w hw).likelihoodObservation
    b.plus = Measure.sum (fun i => w i • (a i).likelihoodObservation.plus) ∧
    b.minus = Measure.sum (fun i => w i • (a i).likelihoodObservation.minus) ∧
    b.outputLaw = Measure.sum (fun i => w i • (a i).likelihoodObservation.outputLaw) := by
  intro b
  let m := mixture a w hw
  let g (z : Sigma F) := (a z.1).logLikelihood z.2
  have hg : Measurable g := measurable_from_branches fun i => (a i).measurable_logLikelihood
  have h : m.logLikelihood =ᵐ[m.outputLaw] g := by
    filter_upwards [density_mixture a w hw] with z hz
    unfold logLikelihood
    exact congrArg ENNReal.log (congrArg₂ HDiv.hDiv hz.1 hz.2)
  refine ⟨?_, ?_, ?_⟩
  · change m.plus.map m.logLikelihood = Measure.sum (fun i => w i • (a i).plus.map (a i).logLikelihood)
    rw [Measure.map_congr (h.filter_mono m.plus_absolutelyContinuous.ae_le)]
    exact map_weighted_branches w (fun i => (a i).plus) hg
  · change m.minus.map m.logLikelihood = Measure.sum (fun i => w i • (a i).minus.map (a i).logLikelihood)
    rw [Measure.map_congr (h.filter_mono m.minus_absolutelyContinuous.ae_le)]
    exact map_weighted_branches w (fun i => (a i).minus) hg
  · change (m.mapStatistic m.logLikelihood m.measurable_logLikelihood).outputLaw =
      Measure.sum (fun i => w i • ((a i).mapStatistic (a i).logLikelihood (a i).measurable_logLikelihood).outputLaw)
    simp only [outputLaw_mapStatistic]
    rw [Measure.map_congr h]
    change (mixture a w hw).outputLaw.map g = _
    rw [outputLaw_mixture]
    exact map_weighted_branches w (fun i => (a i).outputLaw) hg

end Mixtures

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
