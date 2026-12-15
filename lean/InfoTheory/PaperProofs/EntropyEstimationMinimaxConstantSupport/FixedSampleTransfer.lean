import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

/-! The prefix estimator and risk comparison in the de-Poissonization step. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The actual iid law of a finite word. -/
noncomputable def entropyIidWordMeasure {A : Type*} [MeasurableSpace A]
    (P : Measure A) (n : ℕ) : Measure (Fin n → A) :=
  Measure.pi (fun _ => P)

instance entropyIidWordMeasure_probability {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (entropyIidWordMeasure P n) := by
  unfold entropyIidWordMeasure
  infer_instance

/-- The fixed-size prefix consists of the first (k) of the (n) samples. -/
def entropyWordPrefix {A : Type*} {k n : ℕ} (h : k ≤ n) (w : Fin n → A) :
    Fin k → A :=
  fun i => w (Fin.castLE h i)

/-- A prefix of an iid word has exactly the iid law at its shorter length. -/
theorem entropyWordPrefix_measurePreserving {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] {k n : ℕ} (h : k ≤ n) :
    MeasurePreserving (entropyWordPrefix h)
      (entropyIidWordMeasure P n) (entropyIidWordMeasure P k) := by
  classical
  let e : Fin k ↪ Fin n := Fin.castLEEmb h
  have hmeas : Measurable (entropyWordPrefix h : (Fin n → A) → (Fin k → A)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hmeas, ?_⟩
  unfold entropyIidWordMeasure
  symm
  apply Measure.pi_eq
  intro s hs
  let t : Fin n → Set A := Function.extend e s (fun _ => univ)
  have ht (i : Fin k) : t (e i) = s i := e.injective.extend_apply s (fun _ => univ) i
  have he : entropyWordPrefix h ⁻¹' (univ.pi s) =
      ((Finset.univ.map e : Finset (Fin n)) : Set (Fin n)).pi t := by
    ext w
    constructor
    · intro hw j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
      have hi : w (e i) ∈ s i := hw i (mem_univ i)
      simpa only [ht] using hi
    · intro hw
      change ∀ i ∈ univ, w (e i) ∈ s i
      intro i _
      have hi : e i ∈ (Finset.univ.map e : Finset (Fin n)) :=
        Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simpa only [ht] using hw (e i) hi
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), he, Measure.pi_pi_finset, Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _ => congrArg (fun a => P a) (ht i))

/-- Clipping to the entropy interval in the fixed-size estimator. -/
noncomputable def entropyClip (L z : ℝ) : ℝ := min (max z 0) L

theorem entropyClip_mem {L : ℝ} (hL : 0 ≤ L) (z : ℝ) : entropyClip L z ∈ Icc 0 L :=
  ⟨le_min (le_max_right _ _) hL, min_le_right _ _⟩

theorem entropyClip_sq_error_le {L H z : ℝ} (hH : H ∈ Icc 0 L) :
    (entropyClip L z-H)^2 ≤ (z-H)^2 := by
  unfold entropyClip
  by_cases hz : z < 0
  · rw [max_eq_right hz.le, min_eq_left (hH.1.trans hH.2)]
    have h : |0-H| ≤ |z-H| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hH.1), abs_of_nonpos (sub_nonpos.mpr (hz.le.trans hH.1))]
      linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [max_eq_left (le_of_not_gt hz)]
    by_cases h : z ≤ L
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      have he : |L-H| ≤ |z-H| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hH.2),
          abs_of_nonneg (sub_nonneg.mpr (hH.2.trans (le_of_not_ge h)))]
        linarith [le_of_not_ge h]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

private theorem entropy_sq_error_le_of_mem {L H z : ℝ} (hH : H ∈ Icc 0 L) (hz : z ∈ Icc 0 L) :
    (z-H)^2 ≤ L^2 := by
  have h : |z-H| ≤ L := abs_le.mpr ⟨by linarith [hH.2, hz.1], by linarith [hH.1, hz.2]⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The randomized fixed-size estimator uses the Poisson clock when the
prefix fits in the observed word and returns zero otherwise. -/
noncomputable def entropyClippedPrefix {A : Type*} {n : ℕ} (L : ℝ)
    (T : (k : ℕ) → (Fin k → A) → ℝ) (w : Fin n → A) (k : ℕ) : ℝ :=
  if h : k ≤ n then entropyClip L (T k (entropyWordPrefix h w)) else 0

/-- Averaging over the independent Poisson clock gives the deterministic
fixed-size estimator. -/
noncomputable def entropyAveragedPrefix {A : Type*} {n : ℕ} (L : ℝ) (m : ℝ≥0)
    (T : (k : ℕ) → (Fin k → A) → ℝ) (w : Fin n → A) : ℝ :=
  ∫ k, entropyClippedPrefix L T w k ∂poissonMeasure m

private theorem entropyClippedPrefix_mem {A : Type*} {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (T : (k : ℕ) → (Fin k → A) → ℝ) (w : Fin n → A) (k : ℕ) :
    entropyClippedPrefix L T w k ∈ Icc 0 L := by
  unfold entropyClippedPrefix
  split
  · exact entropyClip_mem hL _
  · exact ⟨le_rfl, hL⟩

private theorem entropy_integrable_of_abs_le {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' (measurable_of_countable f).aestronglyMeasurable
    (Eventually.of_forall fun x => h x)

private theorem entropy_averagedPrefix_sq_le {A : Type*} {n : ℕ} {L H : ℝ}
    (hH : H ∈ Icc 0 L) (m : ℝ≥0) (T : (k : ℕ) → (Fin k → A) → ℝ) (w : Fin n → A) :
    (entropyAveragedPrefix L m T w-H)^2 ≤
      ∫ k, (entropyClippedPrefix L T w k-H)^2 ∂poissonMeasure m := by
  let f (k : ℕ) := entropyClippedPrefix L T w k
  have hL : 0 ≤ L := hH.1.trans hH.2
  have hf (k : ℕ) : f k ∈ Icc 0 L := entropyClippedPrefix_mem hL T w k
  have hfi : Integrable f (poissonMeasure m) :=
    entropy_integrable_of_abs_le _ fun k => by
      rw [abs_of_nonneg (hf k).1]
      exact (hf k).2
  have hsub : Integrable (fun k => f k-H) (poissonMeasure m) := hfi.sub (integrable_const H)
  have hsq : Integrable (fun k => (f k-H)^2) (poissonMeasure m) :=
    entropy_integrable_of_abs_le _ fun k => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact entropy_sq_error_le_of_mem hH (hf k)
  have hconv : ConvexOn ℝ univ (fun x : ℝ => x^2) := Even.convexOn_pow (by decide : Even 2)
  have hj := hconv.map_integral_le (by fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hsub hsq
  change (∫ k, f k-H ∂poissonMeasure m)^2 ≤ _ at hj
  rw [integral_sub hfi (integrable_const H), integral_const, probReal_univ, one_smul] at hj
  exact hj

/-- The squared-error comparison after truncation, clipping, and averaging
the Poisson prefix. The right-hand side is the mixed iid-word clipped risk
plus the printed (L^2) overflow penalty. -/
theorem entropyAveragedPrefix_sq_risk_le {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n : ℕ} {L H : ℝ} (hH : H ∈ Icc 0 L)
    (P : Measure A) [IsProbabilityMeasure P] (m : ℝ≥0)
    (T : (k : ℕ) → (Fin k → A) → ℝ) :
    (∫ w, (entropyAveragedPrefix L m T w-H)^2 ∂entropyIidWordMeasure P n) ≤
      (∫ k, (∫ z, (entropyClip L (T k z)-H)^2 ∂entropyIidWordMeasure P k)
        ∂poissonMeasure m) + L^2*(poissonMeasure m).real (Ioi n) := by
  let μ := entropyIidWordMeasure P n
  let ν := poissonMeasure m
  let R (w : Fin n → A) (k : ℕ) := (entropyClippedPrefix L T w k-H)^2
  let B (k : ℕ) := ∫ z, (entropyClip L (T k z)-H)^2 ∂entropyIidWordMeasure P k
  let E (k : ℕ) := (Ioi n).indicator (fun _ => L^2) k
  have hL : 0 ≤ L := hH.1.trans hH.2
  have hRI : Integrable (Function.uncurry R) (μ.prod ν) :=
    entropy_integrable_of_abs_le _ fun p => by
      change |(entropyClippedPrefix L T p.1 p.2-H)^2| ≤ L^2
      rw [abs_of_nonneg (sq_nonneg _)]
      exact entropy_sq_error_le_of_mem hH (entropyClippedPrefix_mem hL T p.1 p.2)
  have hB0 (k : ℕ) : 0 ≤ B k := integral_nonneg fun _ => sq_nonneg _
  have hBI : Integrable B ν := entropy_integrable_of_abs_le _ (C := L^2) fun k => by
    rw [abs_of_nonneg (hB0 k)]
    have hi : Integrable (fun z : Fin k → A => (entropyClip L (T k z)-H)^2)
        (entropyIidWordMeasure P k) :=
      entropy_integrable_of_abs_le _ fun z => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact entropy_sq_error_le_of_mem hH (entropyClip_mem hL _)
    refine (integral_mono hi (integrable_const (L^2)) ?_).trans_eq ?_
    · exact fun z => entropy_sq_error_le_of_mem hH (entropyClip_mem hL _)
    · rw [integral_const, probReal_univ, one_smul]
  have hEI : Integrable E ν := (integrable_const (L^2)).indicator measurableSet_Ioi
  have hR (k : ℕ) : (∫ w, R w k ∂μ) ≤ B k + E k := by
    by_cases hk : k ≤ n
    · have he : E k = 0 := indicator_of_notMem (by exact not_lt.mpr hk) _
      rw [he, add_zero]
      refine le_of_eq ?_
      have hp := entropyWordPrefix_measurePreserving P hk
      have hf : Measurable (fun z : Fin k → A => (entropyClip L (T k z)-H)^2) :=
        measurable_of_countable _
      have hmap := integral_map (μ := μ) hp.measurable.aemeasurable hf.aestronglyMeasurable
      rw [hp.map_eq] at hmap
      refine Eq.trans ?_ hmap.symm
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by simp only [R, entropyClippedPrefix, dif_pos hk]
    · have he : E k = L^2 := indicator_of_mem (by exact lt_of_not_ge hk) _
      simp only [R, entropyClippedPrefix, dif_neg hk, zero_sub, neg_sq, integral_const,
        probReal_univ, one_smul, he]
      exact (pow_le_pow_left₀ hH.1 hH.2 2).trans (le_add_of_nonneg_left (hB0 k))
  calc
    _ ≤ ∫ w, ∫ k, R w k ∂ν ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hRI.integral_prod_left
        (Eventually.of_forall fun w => entropy_averagedPrefix_sq_le hH m T w)
    _ = ∫ k, ∫ w, R w k ∂μ ∂ν := integral_integral_swap hRI
    _ ≤ ∫ k, B k + E k ∂ν := integral_mono hRI.integral_prod_right (hBI.add hEI) hR
    _ = _ := by
      rw [integral_add hBI hEI]
      unfold E
      rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm (ν.real _)]

run_cmd do
  for declaration in #[``entropyWordPrefix_measurePreserving, ``entropyClip_sq_error_le,
      ``entropyAveragedPrefix_sq_risk_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
