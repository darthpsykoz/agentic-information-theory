import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PriorPoissonShortage
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyPriorObservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Total-variation transfer from mixed count laws to the actual fixed-word experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem entropyProbability_real_atom_hasSum {A : Type*} [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] :
    HasSum (fun a => μ.real {a}) 1 := by
  have h := congrArg (fun ν : Measure A => ν univ) (Measure.sum_smul_dirac μ)
  change (Measure.sum fun a => μ {a} • Measure.dirac a) univ = μ univ at h
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    measure_univ, mul_one] at h
  have hs := ENNReal.hasSum_toReal (by rw [h]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun a => measure_ne_top μ {a}), h, ENNReal.toReal_one] at hs
  exact hs

private theorem entropyPriorPoissonAtom_continuous {d : ℕ} (L w : ℝ≥0) (v : Fin (d+1) → ℕ) :
    Continuous (fun x : Fin d → ℝ≥0 => (entropyPriorPoissonCounts L w x).real {v}) := by
  let f (i : Fin d) (x : Fin d → ℝ≥0) :=
    Real.exp (-((x i : ℝ)/(L : ℝ)))*((x i : ℝ)/(L : ℝ))^(v i.castSucc)/((v i.castSucc).factorial : ℝ)
  let c := (poissonMeasure (w/L)).real {v (Fin.last d)}
  have he (x : Fin d → ℝ≥0) : (entropyPriorPoissonCounts L w x).real {v} = (∏ i, f i x)*c := by
    rw [measureReal_def, entropyPriorPoissonCounts, Measure.pi_singleton, ENNReal.toReal_prod,
      Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.snoc_castSucc, f, ← measureReal_def, poissonMeasure_real_singleton, NNReal.coe_div]
    · simp only [Fin.snoc_last, c, measureReal_def]
  simp_rw [he]
  apply Continuous.mul_const
  exact continuous_finsetProd _ fun i _ => by unfold f; fun_prop

/-- Integrating the bounded test against the actual count mixture is
identical to testing the count law conditional on the independent prior draw. -/
theorem entropyPriorMixedCountMass_test_hasSum {d : ℕ} (L w : ℝ≥0)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (f : (Fin (d+1) → ℕ) → ℝ)
    (hf : ∀ v, |f v| ≤ 1) :
    HasSum (fun v => entropyPriorMixedCountMass L w μ v * f v)
      (∫ x, (∫ v, f v ∂entropyPriorPoissonCounts L w x) ∂Measure.pi (fun _ : Fin d => μ)) := by
  let μd := Measure.pi (fun _ : Fin d => μ)
  let Q (v : Fin (d+1) → ℕ) (x : Fin d → ℝ≥0) := (entropyPriorPoissonCounts L w x).real {v}
  let F (v : Fin (d+1) → ℕ) (x : Fin d → ℝ≥0) := Q v x * f v
  have hprob (x : Fin d → ℝ≥0) : HasSum (fun v => Q v x) 1 :=
    entropyProbability_real_atom_hasSum (entropyPriorPoissonCounts L w x)
  have hF (v x) : ‖F v x‖ ≤ Q v x := by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ Q v x from measureReal_nonneg)]
    exact mul_le_of_le_one_right measureReal_nonneg (hf v)
  have hGF (x) : Integrable f (entropyPriorPoissonCounts L w x) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
      (Eventually.of_forall fun v => hf v)
  have hsum (x : Fin d → ℝ≥0) : HasSum (fun v => F v x) (∫ v, f v ∂entropyPriorPoissonCounts L w x) := by
    rw [integral_countable (hGF x)]
    exact ((hprob x).summable.of_norm_bounded (fun v => hF v x)).hasSum
  have hbound : Integrable (fun x => ∑' v, Q v x) μd := by
    have he : (fun x => ∑' v, Q v x) = fun _ => (1 : ℝ) := funext fun x => (hprob x).tsum_eq
    rw [he]
    exact integrable_const _
  have h := hasSum_integral_of_dominated_convergence Q
    (fun v => ((entropyPriorPoissonAtom_continuous L w v).mul_const (f v)).measurable.aestronglyMeasurable)
    (fun v => Eventually.of_forall (hF v)) (Eventually.of_forall fun x => (hprob x).summable) hbound
    (Eventually.of_forall hsum)
  change HasSum (fun v => ∫ x, F v x ∂μd) _ at h
  simpa only [F, integral_mul_const, Q, μd, entropyPriorMixedCountMass] using h

/-- The mixed count singleton masses sum to one. -/
theorem entropyPriorMixedCountMass_hasSum {d : ℕ} (L w : ℝ≥0) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] : HasSum (entropyPriorMixedCountMass (d := d) L w μ) 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    entropyPriorMixedCountMass_test_hasSum (d := d) L w μ (fun _ => 1) (fun _ => by norm_num)

private theorem entropyDiscreteMassTV_test_le {A : Type*} (p q f : A → ℝ)
    (hp : HasSum p 1) (hq : HasSum q 1) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hf : ∀ a, f a ∈ Icc 0 1) :
    |(∑' a, p a*f a) - (∑' a, q a*f a)| ≤ discreteMassTV p q := by
  have hpa := hp.summable
  have hqa := hq.summable
  have hsa : Summable (fun a => |p a-q a|) := (hpa.sub hqa).abs
  have hpb : Summable (fun a => p a*f a) := hpa.of_norm_bounded fun a => by
    rw [Real.norm_of_nonneg (mul_nonneg (hp0 a) (hf a).1)]
    exact mul_le_of_le_one_right (hp0 a) (hf a).2
  have hqb : Summable (fun a => q a*f a) := hqa.of_norm_bounded fun a => by
    rw [Real.norm_of_nonneg (mul_nonneg (hq0 a) (hf a).1)]
    exact mul_le_of_le_one_right (hq0 a) (hf a).2
  have he : (∑' a, p a*f a) - (∑' a, q a*f a) = ∑' a, (p a-q a)*(f a-1/2) := by
    simp_rw [mul_sub, sub_mul]
    rw [(hpb.sub hqb).tsum_sub ((hpa.mul_right _).sub (hqa.mul_right _)), hpb.tsum_sub hqb,
      (hpa.mul_right _).tsum_sub (hqa.mul_right _), tsum_mul_right, tsum_mul_right, hp.tsum_eq, hq.tsum_eq]
    ring
  have hb (a : A) : |(p a-q a)*(f a-1/2)| ≤ |p a-q a|/2 := by
    have h := hf a
    have habs : |f a-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [abs_mul]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left habs (abs_nonneg (p a-q a))
  have hs : Summable (fun a => |(p a-q a)*(f a-1/2)|) :=
    (hsa.div_const 2).of_nonneg_of_le (fun _ => abs_nonneg _) hb
  rw [he]
  calc
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
        Summable (fun a => ‖(p a-q a)*(f a-1/2)‖)))
    _ ≤ ∑' a, |p a-q a|/2 := hs.tsum_le_tsum hb (hsa.div_const 2)
    _ = _ := by rw [discreteMassTV, tsum_div_const]

/-- The actual fixed-word marginal integrated over the product prior. -/
noncomputable def entropyPriorFixedWordMass {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure ℝ≥0) (v : Fin n → Fin (d+1)) : ℝ :=
  ∫ x, (entropyPriorWordMass hw v x : ℝ) ∂Measure.pi (fun _ : Fin d => μ)

private theorem entropyPriorFixedWordMass_test_eq {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (f : (Fin n → Fin (d+1)) → ℝ) :
    (∑ v, entropyPriorFixedWordMass hw μ v * f v) =
      ∫ x, (∫ v, f v ∂entropyIidWordMeasure
        (entropyAlphabetMeasure (entropyNormalizedAugmentedWeights hw x).val
          (entropyNormalizedAugmentedWeights hw x).property) n) ∂Measure.pi (fun _ : Fin d => μ) := by
  unfold entropyPriorFixedWordMass
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ (fun v _ => (entropyPriorWordMass_integrable hw _ v).mul_const (f v))]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_fintype Integrable.of_finite]
  simp only [entropyPriorWordMass_eq_iid_atom hw, smul_eq_mul]

/-- The average probability that the clock is too short under the actual prior. -/
noncomputable def entropyPriorPoissonShortfall {d : ℕ} (L w : ℝ≥0) (n : ℕ) (μ : Measure ℝ≥0) : ℝ :=
  ∫ x, (poissonMeasure (entropyPriorPoissonClock L w x)).real (Iio n) ∂Measure.pi (fun _ : Fin d => μ)

private theorem entropyPriorFixedWordMass_sum {d n : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : ∑ v : Fin n → Fin (d+1), entropyPriorFixedWordMass hw μ v = 1 := by
  simpa only [entropyPriorObservationTarget_univ, entropyPriorFixedWordMass] using
    entropyPriorObservationTarget_sum_univ (n := n) hw 1 (Measure.pi fun _ : Fin d => μ)

private theorem entropyPriorShuffle_test_error {d n : ℕ} {L w : ℝ≥0} (hL : 0 < L) (hw : 0 < w)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (defaultWord : Fin n → Fin (d+1))
    (f : (Fin n → Fin (d+1)) → ℝ) (hf : ∀ v, f v ∈ Icc 0 1) :
    |(∑ v, entropyPriorFixedWordMass hw μ v * f v) -
      (∑' k, entropyPriorMixedCountMass L w μ k * entropyShufflePrefixExpectation defaultWord k f)| ≤
      entropyPriorPoissonShortfall (d := d) L w n μ := by
  let μd : Measure (Fin d → ℝ≥0) := Measure.pi (fun _ : Fin d => μ)
  let g (k : Fin (d+1) → ℕ) := entropyShufflePrefixExpectation defaultWord k f
  let c (x : Fin d → ℝ≥0) := (poissonMeasure (entropyPriorPoissonClock L w x)).real (Iio n)
  let D (x : Fin d → ℝ≥0) := ∫ v, f v ∂entropyIidWordMeasure
    (entropyAlphabetMeasure (entropyNormalizedAugmentedWeights hw x).val
      (entropyNormalizedAugmentedWeights hw x).property) n
  let E (x : Fin d → ℝ≥0) := ∫ k, g k ∂entropyPriorPoissonCounts L w x
  have hD (x : Fin d → ℝ≥0) : D x ∈ Icc 0 1 := by
    unfold D
    refine ⟨integral_nonneg fun v => (hf v).1, ?_⟩
    let P := entropyNormalizedAugmentedWeights hw x
    let μx := entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n
    have h := integral_mono_of_nonneg (μ := μx) (Eventually.of_forall fun v => (hf v).1)
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun v => (hf v).2)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hDev (x : Fin d → ℝ≥0) : D x = ∑ v, (entropyPriorWordMass hw v x : ℝ)*f v := by
    unfold D
    rw [integral_fintype Integrable.of_finite]
    simp only [entropyPriorWordMass_eq_iid_atom hw, smul_eq_mul]
  have hmD : Measurable D := by
    rw [show D = (fun x => ∑ v, (entropyPriorWordMass hw v x : ℝ)*f v) from funext hDev]
    exact Finset.measurable_sum _ (fun v _ =>
      (NNReal.continuous_coe.comp (entropyPriorWordMass_continuous hw v)).measurable.mul_const _)
  have hsum (x : Fin d → ℝ≥0) :
      (poissonMeasure (entropyPriorPoissonClock L w x)).real (Ici n) = 1-c x := by
    unfold c
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have hE (x : Fin d → ℝ≥0) : E x = (1-c x)*D x+(c x)*f defaultWord := by
    change (∫ k, g k ∂entropyPriorPoissonCounts L w x) = _
    rw [entropyPriorPoissonCounts_eq_normalized hL hw]
    have h := entropyShufflePrefix_productPoisson_integral (entropyNormalizedAugmentedWeights hw x).val
      (entropyNormalizedAugmentedWeights hw x).property (entropyPriorPoissonClock L w x) defaultWord f
    rw [hsum x] at h
    exact h
  have hmC : Measurable c := (entropyPoissonClock_shortage_continuous n).measurable.comp (by
    unfold entropyPriorPoissonClock entropyAugmentedTotal
    exact ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).add_const w).div_const L)
  have hmE : Measurable E := by
    rw [show E = (fun x => (1-c x)*D x+(c x)*f defaultWord) from funext hE]
    exact ((measurable_const.sub hmC).mul hmD).add (hmC.mul_const _)
  have hc (x : Fin d → ℝ≥0) : c x ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hE' (x : Fin d → ℝ≥0) : E x ∈ Icc 0 1 := by
    rw [hE]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (hc x).2) (hD x).1)
      (mul_nonneg (hc x).1 (hf defaultWord).1), ?_⟩
    have h := add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (hc x).2) (hD x).2)
      (mul_le_of_le_one_right (hc x).1 (hf defaultWord).2)
    linarith only [h]
  have hiD : Integrable D μd := (integrable_const (1 : ℝ)).mono' hmD.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (hD x).1).trans_le (hD x).2)
  have hiE : Integrable E μd := (integrable_const (1 : ℝ)).mono' hmE.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (hE' x).1).trans_le (hE' x).2)
  have hic : Integrable c μd := (integrable_const (1 : ℝ)).mono' hmC.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (hc x).1).trans_le (hc x).2)
  have hpoint (x : Fin d → ℝ≥0) : |D x-E x| ≤ c x := by
    rw [hE, show D x-((1-c x)*D x+c x*f defaultWord) = c x*(D x-f defaultWord) by ring,
      abs_mul, abs_of_nonneg (hc x).1]
    exact mul_le_of_le_one_right (hc x).1 (abs_le.mpr ⟨by linarith [(hD x).1,(hf defaultWord).2],
      by linarith [(hD x).2,(hf defaultWord).1]⟩)
  have hg (v : Fin (d+1) → ℕ) : |g v| ≤ 1 :=
    let h := entropyShufflePrefixExpectation_mem_Icc defaultWord v f hf
    (abs_of_nonneg h.1).trans_le h.2
  rw [entropyPriorFixedWordMass_test_eq hw μ f,
    (entropyPriorMixedCountMass_test_hasSum L w μ g hg).tsum_eq]
  change |(∫ x, D x ∂μd)-(∫ x, E x ∂μd)| ≤ ∫ x, c x ∂μd
  rw [← integral_sub hiD hiE, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hic
      (Eventually.of_forall fun x => hpoint x))

private theorem entropyFiniteTV_positive_test {A : Type*} [Fintype A]
    (p q : A → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    let f (a : A) : ℝ := if q a ≤ p a then 1 else 0
    discreteMassTV p q = (∑ a, p a * f a) - ∑ a, q a * f a := by
  intro f
  have h (a : A) : p a*f a-q a*f a = (p a-q a+|p a-q a|)/2 := by
    by_cases h : q a ≤ p a
    · simp only [f, if_pos h, mul_one, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have h' : p a ≤ q a := (lt_of_not_ge h).le
      simp only [f, if_neg h, mul_zero, sub_self, abs_of_nonpos (sub_nonpos.mpr h')]
      ring
  rw [← Finset.sum_sub_distrib]
  simp only [h, discreteMassTV, tsum_fintype]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hq, sub_self, zero_add]

/-- The exact total-variation data-processing and shortage estimate for the
fixed-size entropy experiment with normalized random priors. -/
theorem entropyPriorFixedWordMass_tv_le {d n : ℕ} {L w : ℝ≥0} (hL : 0 < L) (hw : 0 < w)
    (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (defaultWord : Fin n → Fin (d+1)) :
    discreteMassTV (entropyPriorFixedWordMass (d := d) (n := n) hw μ) (entropyPriorFixedWordMass hw ν) ≤
      discreteMassTV (entropyPriorMixedCountMass (d := d) L w μ) (entropyPriorMixedCountMass L w ν) +
      entropyPriorPoissonShortfall (d := d) L w n μ + entropyPriorPoissonShortfall (d := d) L w n ν := by
  let p := entropyPriorFixedWordMass (d := d) (n := n) hw μ
  let q := entropyPriorFixedWordMass (d := d) (n := n) hw ν
  let f (a : Fin n → Fin (d+1)) : ℝ := if q a ≤ p a then 1 else 0
  let g (k : Fin (d+1) → ℕ) := entropyShufflePrefixExpectation defaultWord k f
  have hf (v : Fin n → Fin (d+1)) : f v ∈ Icc 0 1 := by unfold f; split <;> simp
  have hg (k : Fin (d+1) → ℕ) : g k ∈ Icc 0 1 :=
    entropyShufflePrefixExpectation_mem_Icc defaultWord k f hf
  let a := ∑ v, p v * f v
  let b := ∑ v, q v * f v
  let A := ∑' k, entropyPriorMixedCountMass L w μ k * g k
  let B := ∑' k, entropyPriorMixedCountMass L w ν k * g k
  have hp : |a-A| ≤ _ := entropyPriorShuffle_test_error hL hw μ defaultWord f hf
  have hq : |b-B| ≤ _ := entropyPriorShuffle_test_error hL hw ν defaultWord f hf
  have hs : |A-B| ≤ _ := entropyDiscreteMassTV_test_le _ _ g
    (entropyPriorMixedCountMass_hasSum L w μ) (entropyPriorMixedCountMass_hasSum L w ν)
    (fun k => integral_nonneg fun _ => measureReal_nonneg) (fun k => integral_nonneg fun _ => measureReal_nonneg) hg
  have ht : discreteMassTV p q = a-b := entropyFiniteTV_positive_test p q
    (entropyPriorFixedWordMass_sum hw μ) (entropyPriorFixedWordMass_sum hw ν)
  change discreteMassTV p q ≤ _
  rw [ht]
  calc
    _ ≤ |a-b| := le_abs_self _
    _ ≤ |a-A|+|A-B|+|B-b| := (abs_sub_le a B b).trans (add_le_add (abs_sub_le a A B) le_rfl)
    _ ≤ _ := by rw [abs_sub_comm B b]; linarith only [hp, hq, hs]

run_cmd do
  for declaration in #[``entropyPriorMixedCountMass_test_hasSum, ``entropyPriorMixedCountMass_hasSum,
      ``entropyPriorFixedWordMass_tv_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
