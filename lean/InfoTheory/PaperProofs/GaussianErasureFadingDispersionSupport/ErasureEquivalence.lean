import InfoTheory.Problems.GaussianErasureChannelDispersion
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENat

open Filter

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

abbrev Block (n : ℕ) := Fin n → ℝ
abbrev Activity (n : ℕ) := Fin n → Bool
abbrev CoherentObservation (n : ℕ) := Block n × Block n

open InfoTheory.Problems.GaussianErasureChannelDispersion (stdGaussN gecOut)

private instance (n : ℕ) : IsProbabilityMeasure (stdGaussN n) := by
  unfold stdGaussN
  infer_instance

noncomputable def activityWeight {n : ℕ} (p : ℝ) (h : Activity n) : ℝ :=
  ∏ i, if h i then p else 1 - p

def gain {n : ℕ} (h : Activity n) : Block n :=
  fun i => if h i then 1 else 0

def coherentOutput {n : ℕ} (x : Block n) (h : Activity n) (z : Block n) :
    CoherentObservation n :=
  (gain h, fun i => gain h i * x i + z i)

def eraseObservation {n : ℕ} (o : CoherentObservation n) : Block n :=
  fun i => o.1 i * o.2 i

noncomputable def restoreObservation {n : ℕ} (z y : Block n) : CoherentObservation n :=
  (fun i => if y i = 0 then 0 else 1, fun i => if y i = 0 then z i else y i)

private theorem measurable_coherentOutput {n : ℕ} (x : Block n) (h : Activity n) :
    Measurable (coherentOutput x h) := by
  fun_prop [coherentOutput]

private theorem measurable_gecOut {n : ℕ} (x : Block n) (h : Activity n) :
    Measurable (gecOut x h) := by
  refine Measurable.of_eval fun i => ?_
  cases hi : h i <;> simp [gecOut, hi]
  fun_prop

private theorem measurable_eraseObservation {n : ℕ} :
    Measurable (eraseObservation (n := n)) := by
  fun_prop [eraseObservation]

private theorem measurable_restoreObservation {n : ℕ} :
    Measurable (fun v : Block n × Block n => restoreObservation v.2 v.1) := by
  have hzero (i : Fin n) : MeasurableSet {a : Block n × Block n | a.1 i = 0} := by
    change MeasurableSet (((fun f : Block n => f i) ∘ Prod.fst) ⁻¹' {(0 : ℝ)})
    exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton _)
  exact (Measurable.of_eval fun i => Measurable.ite (hzero i) measurable_const
    measurable_const).prodMk
    (Measurable.of_eval fun i => Measurable.ite (hzero i)
      ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst))

private theorem erase_coherentOutput {n : ℕ} (x : Block n) (h : Activity n) (z : Block n) :
    eraseObservation (coherentOutput x h z) = gecOut x h z := by
  funext i
  cases hi : h i <;> simp [eraseObservation, coherentOutput, gain, gecOut, hi]

private theorem noGaussianCancellation {n : ℕ} (x : Block n) :
    ∀ᵐ z ∂stdGaussN n, ∀ i, x i + z i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hnull : ∀ᵐ t ∂gaussianReal 0 1, t ≠ -x i := by
    rw [ae_iff]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have heval := (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)).eventually hnull
  exact heval.mono fun t ht hz => ht (by change t i = -x i; linarith)

private def spliceNoise {n : ℕ} (h : Activity n) (v : Block n × Block n) : Block n :=
  fun i => if h i then v.1 i else v.2 i

private theorem measurable_spliceNoise {n : ℕ} (h : Activity n) :
    Measurable (spliceNoise h) := by
  refine Measurable.of_eval fun i => ?_
  cases hi : h i <;> simp [spliceNoise, hi] <;> fun_prop

private theorem map_spliceNoise {n : ℕ} (h : Activity n) :
    ((stdGaussN n).prod (stdGaussN n)).map (spliceNoise h) = stdGaussN n := by
  symm
  unfold stdGaussN
  apply Measure.pi_eq
  intro s hs
  let a : Fin n → Set ℝ := fun i => if h i then s i else univ
  let b : Fin n → Set ℝ := fun i => if h i then univ else s i
  have heq : (spliceNoise h) ⁻¹' Set.pi univ s = (Set.pi univ a) ×ˢ (Set.pi univ b) := by
    ext v
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro H
      exact ⟨fun i => by
          specialize H i
          cases hi : h i
          · simp [a, hi]
          · simpa [a, spliceNoise, hi] using H,
        fun i => by
          specialize H i
          cases hi : h i
          · simpa [b, spliceNoise, hi] using H
          · simp [b, hi]⟩
    · intro H i
      cases hi : h i
      · simpa [b, spliceNoise, hi] using H.2 i
      · simpa [a, spliceNoise, hi] using H.1 i
  rw [Measure.map_apply (measurable_spliceNoise h) (MeasurableSet.pi countable_univ
    (fun i _ => hs i)), heq, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases hi : h i <;> simp [a, b, hi]

private theorem restore_gecOut {n : ℕ} (x : Block n) (h : Activity n) :
    (fun v : Block n × Block n => restoreObservation v.2 (gecOut x h v.1)) =ᵐ[
      (stdGaussN n).prod (stdGaussN n)]
    fun v => coherentOutput x h (spliceNoise h v) := by
  have hfst : MeasurePreserving (Prod.fst : Block n × Block n → Block n)
      ((stdGaussN n).prod (stdGaussN n)) (stdGaussN n) := measurePreserving_fst
  refine (hfst.quasiMeasurePreserving.tendsto_ae.eventually (noGaussianCancellation x)).mono fun v hv => ?_
  apply Prod.ext
  · funext i
    cases hi : h i <;> simp [restoreObservation, gecOut, coherentOutput, gain, hi, hv i]
  · funext i
    cases hi : h i <;>
      simp [restoreObservation, gecOut, coherentOutput, gain, spliceNoise, hi, hv i]

noncomputable def errorIndicator {α : Type*} {M : ℕ}
    (dec : α → Fin M) (m : Fin M) (a : α) : ℝ :=
  if dec a = m then 0 else 1

private theorem measurable_errorIndicator {α : Type*} [MeasurableSpace α] {M : ℕ}
    {dec : α → Fin M} (hdec : Measurable dec) (m : Fin M) :
    Measurable (errorIndicator dec m) :=
  Measurable.ite (hdec (measurableSet_singleton m)) measurable_const measurable_const

private theorem integrable_errorIndicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {M : ℕ}
    {dec : α → Fin M} (hdec : Measurable dec) (m : Fin M) :
    Integrable (errorIndicator dec m) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_errorIndicator hdec m).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro a
  by_cases hm : dec a = m <;> simp [errorIndicator, hm]

/-- Average block error. The weights are the joint law of independent
Bernoulli activity coordinates. The inner integral is the Gaussian error probability. -/
noncomputable def averageError {n M : ℕ} {α : Type*} (p : ℝ) (enc : Fin M → Block n)
    (output : Block n → Activity n → Block n → α) (dec : α → Fin M) : ℝ :=
  (∑ m, ∑ h : Activity n, activityWeight p h *
    ∫ z, errorIndicator (fun w => dec (output (enc m) h w)) m z ∂stdGaussN n) / M

/-- Discarding the inactive outputs of the coherent channel preserves every codeword's
error when the decoder is pulled back from the erasure channel. -/
theorem averageError_eraseObservation {n M : ℕ} (p : ℝ) (enc : Fin M → Block n)
    (dec : Block n → Fin M) :
    averageError p enc coherentOutput (dec ∘ eraseObservation) =
      averageError p enc gecOut dec := by
  simp only [averageError, Function.comp_apply, erase_coherentOutput]

private theorem integral_restore_error {n M : ℕ} (x : Block n) (h : Activity n)
    {dec : CoherentObservation n → Fin M} (hdec : Measurable dec) (m : Fin M) :
    (∫ seed, ∫ z, errorIndicator (fun w => dec (restoreObservation seed (gecOut x h w))) m z
      ∂stdGaussN n ∂stdGaussN n) =
      ∫ z, errorIndicator (dec ∘ coherentOutput x h) m z ∂stdGaussN n := by
  let μ := stdGaussN n
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stdGaussN n))
  let f : Block n × Block n → ℝ :=
    fun v => errorIndicator (fun w => dec (restoreObservation w.2 (gecOut x h w.1))) m v
  have hm : Measurable (fun v : Block n × Block n =>
      dec (restoreObservation v.2 (gecOut x h v.1))) :=
    hdec.comp (measurable_restoreObservation.comp
      (((measurable_gecOut x h).comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable f (μ.prod μ) := integrable_errorIndicator _ hm _
  change (∫ seed, ∫ z, f (z, seed) ∂μ ∂μ) = _
  rw [← integral_prod_symm f hi]
  calc
    _ = ∫ v, errorIndicator (dec ∘ coherentOutput x h) m (spliceNoise h v) ∂μ.prod μ := by
      apply integral_congr_ae
      exact (restore_gecOut x h).mono fun v hv => by simp [f, errorIndicator, hv]
    _ = _ := by
      rw [← integral_map (measurable_spliceNoise h).aemeasurable
        (measurable_errorIndicator (hdec.comp (measurable_coherentOutput x h)) m).aestronglyMeasurable, map_spliceNoise]

/-- For a deterministic coherent decoder, a single deterministic Gaussian completion
of the erased coordinates gives a measurable erasure decoder with no larger average
error. The completion is selected after averaging over the whole codebook. -/
theorem erasure_decoder_of_coherent {n M : ℕ} (p : ℝ) (enc : Fin M → Block n)
    {dec : CoherentObservation n → Fin M} (hdec : Measurable dec) :
    ∃ d : Block n → Fin M, Measurable d ∧
      averageError p enc gecOut d ≤ averageError p enc coherentOutput dec := by
  let μ := stdGaussN n
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stdGaussN n))
  let d : Block n → Block n → Fin M := fun seed y => dec (restoreObservation seed y)
  let e : Fin M → Activity n → Block n → ℝ := fun m h seed =>
    ∫ z, errorIndicator (fun w => d seed (gecOut (enc m) h w)) m z ∂μ
  have hi (m : Fin M) (h : Activity n) : Integrable (e m h) μ := by
    let f : Block n × Block n → ℝ :=
      fun v => errorIndicator (fun w => d w.1 (gecOut (enc m) h w.2)) m v
    have hm : Measurable (fun v : Block n × Block n => d v.1 (gecOut (enc m) h v.2)) :=
      hdec.comp (measurable_restoreObservation.comp
        (((measurable_gecOut (enc m) h).comp measurable_snd).prodMk measurable_fst))
    exact (integrable_errorIndicator (μ.prod μ) hm m).integral_prod_left
  have hs (m : Fin M) : Integrable (fun seed => ∑ h : Activity n,
      activityWeight p h * e m h seed) μ :=
    integrable_finsetSum _ fun h _ => (hi m h).const_mul _
  have hall : Integrable (fun seed => averageError p enc gecOut (d seed)) μ := by
    exact (integrable_finsetSum _ fun m _ => hs m).div_const _
  have heq : (∫ seed, averageError p enc gecOut (d seed) ∂μ) =
      averageError p enc coherentOutput dec := by
    change (∫ seed, (∑ m, ∑ h : Activity n, activityWeight p h * e m h seed) / (M : ℝ) ∂μ) = _
    rw [integral_div, integral_finsetSum (f := fun m seed =>
      ∑ h : Activity n, activityWeight p h * e m h seed) _ (fun m _ => hs m)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum (f := fun h seed => activityWeight p h * e m h seed)
      _ (fun h _ => (hi m h).const_mul _)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_const_mul, integral_restore_error (enc m) h hdec m]
    rfl
  obtain ⟨seed, hseed⟩ := exists_le_integral hall
  exact ⟨d seed, hdec.comp (measurable_restoreObservation.comp
    (measurable_id.prodMk measurable_const)), hseed.trans_eq heq⟩

/-- Achievability with a common encoder that has no state information, and
either a block power inequality or an exact shell constraint. -/
def IsAchievable {n : ℕ} {α : Type*} [MeasurableSpace α]
    (output : Block n → Activity n → Block n → α) (M : ℕ)
    (p P ε : ℝ) (shell : Bool) : Prop :=
  1 ≤ M ∧ ∃ (enc : Fin M → Block n) (dec : α → Fin M),
    Measurable dec ∧
    (∀ m, if shell then (∑ i, enc m i ^ 2) = n * P
          else (∑ i, enc m i ^ 2) ≤ n * P) ∧ averageError p enc output dec ≤ ε

/-- Matching each achievable message count preserves the encoder and power constraint. -/
theorem achievable_erasure_iff_coherent {n M : ℕ} (p P ε : ℝ) (shell : Bool) :
    IsAchievable (gecOut (n := n)) M p P ε shell ↔
      IsAchievable (coherentOutput (n := n)) M p P ε shell := by
  constructor
  · rintro ⟨hM, enc, dec, hdec, hpower, herror⟩
    exact ⟨hM, enc, dec ∘ eraseObservation, hdec.comp measurable_eraseObservation, hpower,
      (averageError_eraseObservation p enc dec).le.trans herror⟩
  · rintro ⟨hM, enc, dec, hdec, hpower, herror⟩
    obtain ⟨d, hd, hle⟩ := erasure_decoder_of_coherent p enc hdec
    exact ⟨hM, enc, d, hd, hpower, hle.trans herror⟩

/-- The optimum is the supremum over positive achievable integer sizes.
Using an extended natural preserves equality without any finiteness premise. -/
noncomputable def optimalAverageSize {n : ℕ} {α : Type*} [MeasurableSpace α]
    (output : Block n → Activity n → Block n → α)
    (p P ε : ℝ) (shell : Bool) : ℕ∞ :=
  sSup ((fun M : ℕ => (M : ℕ∞)) '' {M | IsAchievable output M p P ε shell})

/-- Theorem 3(1). The optimal code sizes for the two observations agree.
Instantiating `shell` at false and true gives the two asserted equalities. -/
theorem optimalAverageSize_erasure_eq_coherent (n : ℕ) (p P ε : ℝ) (shell : Bool) :
    optimalAverageSize (gecOut (n := n)) p P ε shell =
      optimalAverageSize (coherentOutput (n := n)) p P ε shell := by
  have hs : {M | IsAchievable (gecOut (n := n)) M p P ε shell} =
      {M | IsAchievable (coherentOutput (n := n)) M p P ε shell} :=
    Set.ext fun _ => achievable_erasure_iff_coherent p P ε shell
  simp only [optimalAverageSize, hs]

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
