import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Non-degeneracy of the infinite-word differences in Appendix C. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open FormalMultilinearSeries Filter Set MeasureTheory Metric
open scoped Topology NNReal ENNReal

theorem power_series_separate (c : ℕ → ℝ) {C : ℝ} (hb : ∀ n, ‖c n‖ ≤ C)
    (h : c ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b < 1) :
    ∃ t ∈ Icc a b, (∑' n, t ^ n * c n) ≠ 0 := by
  let p := ofScalars ℝ c
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound C (r := 1) (fun n => by simpa [p,ofScalars_norm] using hb n)
  have hp := p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)
  have hi : Ioo (-1:ℝ) 1 ⊆ eball (0:ℝ) p.radius := by
    intro t ht
    rw [mem_eball,edist_dist,Real.dist_eq,sub_zero]
    apply lt_of_lt_of_le _ hr
    exact ENNReal.ofReal_lt_one.mpr (abs_lt.mpr ht)
  obtain ⟨t,ht,ht'⟩ := exists_between hab
  by_contra! he
  have hz : p.sum =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioo_mem_nhds ht ht'] with u hu
    change ofScalarsSum c u = (0 : ℝ)
    rw [ofScalars_sum_eq]
    exact (tsum_congr fun n => mul_comm (c n) (u ^ n)).trans (he u (Ioo_subset_Icc_self hu))
  have hall := (hp.analyticOnNhd.mono hi).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo (show t ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,by linarith⟩) hz
  have heq : p.sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with x hx
    exact hall hx
  exact h ((ofScalars_series_eq_zero ℝ).mp (hp.hasFPowerSeriesAt.eq_zero_of_eventually heq))

variable {α : Type} [Fintype α]

theorem digit_separation (digit : α → ℝ) (hl : Function.Injective digit)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (u v : ℕ → α) (hne : u ≠ v) :
    ∃ t ∈ Icc a b, (∑' n, t ^ n * (digit (u n) - digit (v n))) ≠ 0 := by
  refine power_series_separate (fun n => digit (u n) - digit (v n)) (C := ‖digit‖ + ‖digit‖) ?_ ?_ ha hab hb
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm digit _) (norm_le_pi_norm digit _))
  · intro h
    exact hne (funext fun n => hl (sub_eq_zero.mp (congrFun h n)))


variable [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]

def digitLaw (p : Measure α) (r : ℝ) (d : α → ℝ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ => p).map (fun u => ∑' n : ℕ, r ^ n * d (u n))

def lowerHausdorffDim (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (s : Set ℝ) (_ : MeasurableSet s) (_ : 0 < μ s), dimH s

def digitEntropy (p : Measure α) : ℝ :=
  ∑ i : α, -(p {i}).toReal * Real.log (p {i}).toReal

/-- CITED Hochman, Annals of Mathematics 180 (2014), Theorems 1.7 and 1.8,
pp. 781–782. Common positive analytic contraction r and analytic centers c,
with translations −r c. The conclusion is uniform over probability vectors. -/
def HochmanAnalytic (α : Type) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (r : ℝ → ℝ) (c : α → ℝ → ℝ),
    AnalyticOnNhd ℝ r (Icc a b) →
    (∀ i, AnalyticOnNhd ℝ (c i) (Icc a b)) →
    (∀ t ∈ Icc a b, r t ∈ Ioo (0:ℝ) 1) →
    (∀ u v : ℕ → α, u ≠ v → ∃ t ∈ Icc a b,
      (∑' n, (r t)^n * (-r t * c (u n) t - -r t * c (v n) t)) ≠ 0) →
    ∃ E : Set ℝ, dimH E = 0 ∧ ∀ t ∈ Icc a b, t ∉ E →
      ∀ p : Measure α, IsProbabilityMeasure p →
        lowerHausdorffDim (digitLaw p (r t) (fun i => -r t * c i t)) =
          ENNReal.ofReal (min 1 (digitEntropy p / Real.log (1 / r t)))

theorem uniform_digit_entropy :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) ∧
    digitEntropy (Measure.uniformOfFinset (Finset.univ : Finset α)) =
      Real.log (Fintype.card α) := by
  classical
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · constructor
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, Fintype.card_ne_zero]
  · simp [digitEntropy,ENNReal.toReal_inv,Real.log_inv]

theorem real_null_of_dimH_zero {E : Set ℝ} (hE : dimH E = 0) : volume E = 0 := by
  rw [← hausdorffMeasure_real]
  exact hausdorffMeasure_of_dimH_lt (s := E) (d := 1) (by simp [hE])

theorem hochman_interval (h : HochmanAnalytic α) (digit : α → ℝ) (hl : Function.Injective digit)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      lowerHausdorffDim (digitLaw (Measure.uniformOfFinset Finset.univ) t digit) =
        ENNReal.ofReal (min 1 (Real.log (Fintype.card α) / Real.log (1/t))) := by
  let c := fun i t => -digit i / t
  have ht (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have he (t : ℝ) (hu : t ∈ Icc a b) (i : α) : -t * c i t = digit i := by
    have hn := (ht t hu).1.ne'
    unfold c
    field_simp
  have hc (i : α) : AnalyticOnNhd ℝ (c i) (Icc a b) :=
    analyticOnNhd_const.div analyticOnNhd_id (fun t hu => (ht t hu).1.ne')
  obtain ⟨E,hE,hout⟩ := h a b hab (fun x => x) c analyticOnNhd_id hc ht (by
    intro u v hv
    obtain ⟨t,hu,hd⟩ := digit_separation digit hl ha hab hb u v hv
    exact ⟨t,hu,by simpa only [he t hu] using hd⟩)
  have hnull := real_null_of_dimH_zero hE
  have he' : ∀ᵐ t : ℝ, t ∉ E := by simpa [ae_iff] using hnull
  filter_upwards [he'] with t hv hu
  obtain ⟨hp,hp'⟩ := uniform_digit_entropy (α := α)
  simpa only [he t hu,hp'] using hout t hu hv _ hp


/-- Theorem B, for every finite nonempty alphabet with distinct real digits.
The only external premise is the analytic family theorem above. -/
theorem hochman_specialization (h : HochmanAnalytic α) (digit : α → ℝ)
    (hl : Function.Injective digit) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      lowerHausdorffDim (digitLaw (Measure.uniformOfFinset Finset.univ) t digit) =
        ENNReal.ofReal (min 1 (Real.log (Fintype.card α) / Real.log (1/t))) := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hi (n : ℕ) : ∀ᵐ t : ℝ, δ n < 1 - δ n → t ∈ Icc (δ n) (1 - δ n) →
      lowerHausdorffDim (digitLaw (Measure.uniformOfFinset Finset.univ) t digit) =
        ENNReal.ofReal (min 1 (Real.log (Fintype.card α) / Real.log (1/t))) := by
    have hp : 0 < δ n := by unfold δ; positivity
    by_cases hs : δ n < 1 - δ n
    · exact (hochman_interval h digit hl hp hs (sub_lt_self _ hp)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ he => (hs he).elim
  filter_upwards [ae_all_iff.mpr hi] with t ht hu
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hu.1 (sub_pos.mpr hu.2))
  have h1 : δ n < t := (lt_min_iff.mp hn).1
  have h2 : δ n < 1 - t := (lt_min_iff.mp hn).2
  exact ht n (by linarith) ⟨h1.le,by linarith⟩


run_cmd do
  for result in #[``power_series_separate, ``digit_separation, ``uniform_digit_entropy, ``real_null_of_dimH_zero, ``hochman_interval, ``hochman_specialization] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
