import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleTransfer
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CountCode
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The exact independent Poisson count law of an iid word with a Poisson clock. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

open InfoTheory.PaperProofs.RenewalCtwRedundancy
  (histogram histogram_sum histogram_prod histogram_fiber_card)

/-- The probability measure of the actual simplex weights. -/
noncomputable def entropyAlphabetMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) : Measure A :=
  (PMF.ofFintype (fun a => (p a : ℝ≥0∞)) (by exact_mod_cast hp)).toMeasure

instance entropyAlphabetMeasure_probability {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) : IsProbabilityMeasure (entropyAlphabetMeasure p hp) := by
  unfold entropyAlphabetMeasure
  infer_instance

/-- The natural number count of each symbol in the actual word. -/
def entropyWordCounts {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (w : Fin n → A) :
    A → ℕ :=
  fun a => (histogram w a : ℕ)

theorem entropyWordCounts_sum {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (w : Fin n → A) : ∑ a, entropyWordCounts w a = n :=
  histogram_sum w

/-- The histogram law of a word of a fixed length. -/
noncomputable def entropyHistogramMeasure {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] (P : Measure A) (n : ℕ) : Measure (A → ℕ) :=
  (entropyIidWordMeasure P n).map entropyWordCounts

instance entropyHistogramMeasure_probability {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : Measure A) [IsProbabilityMeasure P]
    (n : ℕ) : IsProbabilityMeasure (entropyHistogramMeasure P n) := by
  unfold entropyHistogramMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

private theorem entropyWordCounts_fiber_card {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (v : A → ℕ) (hv : ∑ a, v a = n) :
    (Finset.univ.filter fun w : Fin n → A => entropyWordCounts w = v).card =
      Nat.multinomial Finset.univ v := by
  let b (a : A) : Fin (n+1) := ⟨v a, by
    have hba := Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) (Finset.mem_univ a)
    rw [hv] at hba
    exact Nat.lt_succ_of_le hba⟩
  have hb : ∑ a, (b a : ℕ) = n := hv
  rw [← histogram_fiber_card b hb]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he
    funext a
    apply Fin.ext
    exact congrFun he a
  · intro he
    funext a
    exact congrArg Fin.val (congrFun he a)

private theorem entropyHistogramMeasure_real_singleton {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) {n : ℕ} (v : A → ℕ) (hv : ∑ a, v a = n) :
    (entropyHistogramMeasure (entropyAlphabetMeasure p hp) n).real {v} =
      (Nat.multinomial Finset.univ v : ℝ) * ∏ a, (p a : ℝ)^v a := by
  let P := entropyAlphabetMeasure p hp
  let F := Finset.univ.filter fun w : Fin n → A => entropyWordCounts w = v
  have hF : (entropyWordCounts : (Fin n → A) → A → ℕ) ⁻¹' {v} =
      ⋃ w ∈ F, ({w} : Set (Fin n → A)) := by
    ext w
    simp [F]
  have hD : (F : Set (Fin n → A)).PairwiseDisjoint (fun w => ({w} : Set (Fin n → A))) := by
    intro x hx y hy hxy
    simpa using hxy
  have hAtom (w : Fin n → A) (hw : w ∈ F) :
      (entropyIidWordMeasure P n).real {w} = ∏ a, (p a : ℝ)^v a := by
    have hcounts : entropyWordCounts w = v := (Finset.mem_filter.mp hw).2
    rw [measureReal_def, entropyIidWordMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
    unfold P entropyAlphabetMeasure
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
      ENNReal.coe_toReal]
    exact (histogram_prod w (fun a => (p a : ℝ))).symm.trans
      (Finset.prod_congr rfl fun a _ => congrArg ((p a : ℝ) ^ ·) (congrFun hcounts a))
  change (entropyHistogramMeasure P n).real {v} = _
  rw [measureReal_def, entropyHistogramMeasure,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hF,
    ← measureReal_def, measureReal_biUnion_finset hD (fun _ _ => measurableSet_singleton _)]
  rw [Finset.sum_congr rfl hAtom, Finset.sum_const, nsmul_eq_mul,
    entropyWordCounts_fiber_card v hv]

private theorem entropyHistogramMeasure_singleton_of_ne {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) {n : ℕ} (v : A → ℕ) (hv : ∑ a, v a ≠ n) :
    entropyHistogramMeasure P n {v} = 0 := by
  rw [entropyHistogramMeasure, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hempty : (entropyWordCounts : (Fin n → A) → A → ℕ) ⁻¹' {v} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    change entropyWordCounts w = v at hw
    exact hv (hw ▸ entropyWordCounts_sum w)
  rw [hempty, measure_empty]

private theorem poissonPrefixCount_real_singleton {A : Type*} [Fintype A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) (m : ℝ≥0)
    (v : A → ℕ) {n : ℕ} (hv : ∑ a, v a = n) :
    (Measure.pi (fun a => poissonMeasure (m*p a))).real {v} =
      (poissonMeasure m).real {n} *
        ((Nat.multinomial Finset.univ v : ℝ) * ∏ a, (p a : ℝ)^(v a)) := by
  have hs : ∑ a, (m : ℝ)*(p a : ℝ) = (m : ℝ) := by
    rw [← Finset.mul_sum, ← NNReal.coe_sum, hp, NNReal.coe_one, mul_one]
  have he : (∏ a, Real.exp (-((m*p a : ℝ≥0) : ℝ))) = Real.exp (-(m : ℝ)) := by
    simp_rw [NNReal.coe_mul, ← Real.exp_sum, Finset.sum_neg_distrib, hs]
  have hw : (∏ a, (m*p a : ℝ≥0)^v a / ((v a).factorial : ℝ)) =
      (m : ℝ)^n * (∏ a, (p a : ℝ)^v a) / ∏ a, ((v a).factorial : ℝ) := by
    simp_rw [NNReal.coe_mul, mul_pow]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hv]
  have hfac : (∏ a, ((v a).factorial : ℝ))*(Nat.multinomial Finset.univ v : ℝ) = (n ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ v).trans (congrArg Nat.factorial hv)
  have hd : (∏ a, ((v a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => by positivity
  have hi : (∏ a, ((v a).factorial : ℝ))⁻¹ =
      (Nat.multinomial Finset.univ v : ℝ)/(n ! : ℝ) := by
    apply (eq_div_iff (by positivity : (n ! : ℝ) ≠ 0)).mpr
    rw [← hfac, inv_mul_cancel_left₀ hd]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton, mul_div_assoc]
  rw [Finset.prod_mul_distrib, he, hw, div_eq_mul_inv, hi]
  ring

/-- Mixing the actual iid histogram laws with the Poisson clock gives exactly
the product of the symbolwise Poisson count laws. -/
theorem entropyPoissonClock_histogram_eq_product {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) (m : ℝ≥0) :
    Measure.sum (fun k => poissonMeasure m {k} • entropyHistogramMeasure (entropyAlphabetMeasure p hp) k) =
      Measure.pi (fun a => poissonMeasure (m*p a)) := by
  apply Measure.ext_of_singleton
  intro v
  let n := ∑ a, v a
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul]
    have h₁ : poissonMeasure m {n} * entropyHistogramMeasure (entropyAlphabetMeasure p hp) n {v} ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have h₂ : Measure.pi (fun a => poissonMeasure (m*p a)) {v} ≠ ⊤ := measure_ne_top _ _
    apply (ENNReal.toReal_eq_toReal_iff' h₁ h₂).mp
    rw [ENNReal.toReal_mul]
    change (poissonMeasure m).real {n} *
      (entropyHistogramMeasure (entropyAlphabetMeasure p hp) n).real {v} =
        (Measure.pi (fun a => poissonMeasure (m*p a))).real {v}
    rw [entropyHistogramMeasure_real_singleton p hp v (rfl : (∑ a, v a) = n)]
    exact (poissonPrefixCount_real_singleton p hp m v (rfl : (∑ a, v a) = n)).symm
  · intro k hk
    have hk' : ∑ a, v a ≠ k := Ne.symm hk
    rw [smul_apply, entropyHistogramMeasure_singleton_of_ne _ v hk', smul_zero]

/-- Mixing the iid histogram integrals with the Poisson clock gives the
expectation under the actual independent Poisson count law. -/
theorem entropyPoissonClock_histogram_integral {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) (m : ℝ≥0)
    (f : (A → ℕ) → ℝ) {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    (∫ k, (∫ w, f (entropyWordCounts w)
      ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) k) ∂poissonMeasure m) =
      ∫ v, f v ∂Measure.pi (fun a => poissonMeasure (m*p a)) := by
  let P := entropyAlphabetMeasure p hp
  let μk (k : ℕ) := entropyHistogramMeasure P k
  have hf : Measurable f := measurable_of_countable _
  have hi : Integrable f (Measure.pi (fun a => poissonMeasure (m*p a))) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun v => hC v)
  have hμ := entropyPoissonClock_histogram_eq_product p hp m
  rw [← hμ] at hi ⊢
  rw [integral_sum_measure hi, integral_poissonMeasure]
  apply tsum_congr
  intro k
  have hword : (∫ w, f (entropyWordCounts w) ∂entropyIidWordMeasure P k) = ∫ v, f v ∂μk k := by
    symm
    exact integral_map (measurable_of_countable entropyWordCounts).aemeasurable hf.aestronglyMeasurable
  rw [hword, integral_smul_measure, ← measureReal_def, poissonMeasure_real_singleton]

/-- The actual fixed-word deterministic prefix estimator has squared error
at most the product-Poisson risk plus the exact Poisson overflow penalty. -/
theorem entropyAveragedPrefix_poisson_risk_le {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {n : ℕ} {L H : ℝ} (hH : H ∈ Icc 0 L)
    (p : A → ℝ≥0) (hp : ∑ a, p a = 1) (m : ℝ≥0) (T : (A → ℕ) → ℝ)
    (hT : Integrable (fun v => (T v-H)^2) (Measure.pi (fun a => poissonMeasure (m*p a)))) :
    (∫ w, (entropyAveragedPrefix L m (fun _ w => T (entropyWordCounts w)) w-H)^2
      ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) n) ≤
      (∫ v, (T v-H)^2 ∂Measure.pi (fun a => poissonMeasure (m*p a))) +
        L^2*(poissonMeasure m).real (Ioi n) := by
  have hL : 0 ≤ L := hH.1.trans hH.2
  let f (v : A → ℕ) := (entropyClip L (T v)-H)^2
  have hbound (v : A → ℕ) : |f v| ≤ L^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hv := entropyClip_mem hL (T v)
    have he : |entropyClip L (T v)-H| ≤ L :=
      abs_le.mpr ⟨by linarith [hH.2, hv.1], by linarith [hH.1, hv.2]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hC := entropyAveragedPrefix_sq_risk_le (n := n) hH
    (entropyAlphabetMeasure p hp) m (fun _ w => T (entropyWordCounts w))
  change _ ≤ (∫ k, ∫ w, f (entropyWordCounts w)
    ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) k ∂poissonMeasure m) +
      L^2*(poissonMeasure m).real (Ioi n) at hC
  rw [entropyPoissonClock_histogram_integral p hp m f hbound] at hC
  exact hC.trans (add_le_add
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hT
      (Eventually.of_forall fun v => entropyClip_sq_error_le hH)) le_rfl)

run_cmd do
  for declaration in #[``entropyPoissonClock_histogram_eq_product,
      ``entropyPoissonClock_histogram_integral, ``entropyAveragedPrefix_poisson_risk_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
