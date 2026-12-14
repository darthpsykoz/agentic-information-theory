import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! The scalar normalization and almost-sure finite support of the tilted Poisson counts. -/

open Filter MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The pointwise cap maximum in the manuscript's scalar Poisson Shtarkov sum. -/
noncomputable def cappedPoissonMass (a : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  poissonMeasure (min (k : ℝ≥0) a) {k}

/-- The scalar Poisson Shtarkov normalization. -/
noncomputable def poissonShtarkovSum (a : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, cappedPoissonMass a k

theorem cappedPoissonMass_zero (a : ℝ≥0) : cappedPoissonMass a 0 = 1 := by
  simp [cappedPoissonMass, poissonMeasure_singleton]

theorem one_le_poissonShtarkovSum (a : ℝ≥0) : 1 ≤ poissonShtarkovSum a := by
  rw [← cappedPoissonMass_zero a]
  exact ENNReal.le_tsum 0

theorem poissonShtarkovSum_le_exp (a : ℝ≥0) :
    poissonShtarkovSum a ≤ ENNReal.ofReal (Real.exp a) := by
  have hs : HasSum (fun n : ℕ => (a : ℝ)^n / (n.factorial : ℝ)) (Real.exp a) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (a : ℝ)
  have hnonneg (k : ℕ) : 0 ≤ (a : ℝ)^k / (k.factorial : ℝ) := by positivity
  have heq := ENNReal.ofReal_tsum_of_nonneg hnonneg hs.summable
  rw [hs.tsum_eq] at heq
  rw [heq]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [cappedPoissonMass, poissonMeasure_singleton]
  apply ENNReal.ofReal_le_ofReal
  have hm : ((min (k : ℝ≥0) a : ℝ≥0) : ℝ) ≤ a := min_le_right _ _
  have he : Real.exp (-((min (k : ℝ≥0) a : ℝ≥0) : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by
    simpa only [one_mul] using pow_le_pow_left₀ (by positivity) hm k)

private theorem poissonShtarkovSum_ne_top (a : ℝ≥0) : poissonShtarkovSum a ≠ ∞ :=
  ne_of_lt ((poissonShtarkovSum_le_exp a).trans_lt ENNReal.ofReal_lt_top)

private theorem poissonShtarkovSum_ne_zero (a : ℝ≥0) : poissonShtarkovSum a ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (one_le_poissonShtarkovSum a))

/-- The infinite product of the scalar normalizers is the exponential of a
convergent sum of logs and is strictly positive. -/
theorem poissonShtarkovSum_product (a : ℕ → ℝ≥0)
    (ha : Summable fun j => (a j : ℝ)) :
    Multipliable (fun j => (poissonShtarkovSum (a j)).toReal) ∧
      0 < ∏' j, (poissonShtarkovSum (a j)).toReal := by
  have hpos (j : ℕ) : 0 < (poissonShtarkovSum (a j)).toReal :=
    ENNReal.toReal_pos (poissonShtarkovSum_ne_zero _) (poissonShtarkovSum_ne_top _)
  have hlarge (j : ℕ) : 1 ≤ (poissonShtarkovSum (a j)).toReal := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (poissonShtarkovSum_ne_top _) (one_le_poissonShtarkovSum (a j))
  have hsmall (j : ℕ) : (poissonShtarkovSum (a j)).toReal ≤ Real.exp (a j) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (poissonShtarkovSum_le_exp (a j))
  have hlog (j : ℕ) : 0 ≤ Real.log (poissonShtarkovSum (a j)).toReal :=
    Real.log_nonneg (hlarge j)
  have hbound (j : ℕ) : Real.log (poissonShtarkovSum (a j)).toReal ≤ (a j : ℝ) := by
    have h := Real.log_le_log (hpos j) (hsmall j)
    rwa [Real.log_exp] at h
  have hs : Summable (fun j => Real.log (poissonShtarkovSum (a j)).toReal) :=
    Summable.of_nonneg_of_le hlog hbound ha
  exact ⟨(Real.hasProd_of_hasSum_log hpos hs.hasSum).multipliable, by
    rw [← Real.rexp_tsum_eq_tprod hpos hs]
    exact Real.exp_pos _⟩

/-- The exact tilted Poisson probability mass function. -/
noncomputable def tiltedPoissonLaw (a : ℝ≥0) : PMF ℕ :=
  ⟨fun k => cappedPoissonMass a k / poissonShtarkovSum a, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (poissonShtarkovSum_ne_zero a) (poissonShtarkovSum_ne_top a)⟩

theorem tiltedPoissonLaw_apply (a : ℝ≥0) (k : ℕ) :
    tiltedPoissonLaw a k = cappedPoissonMass a k / poissonShtarkovSum a := rfl

private theorem tiltedPoissonLaw_real_zero (a : ℝ≥0) :
    (tiltedPoissonLaw a).toMeasure.real {0} = (poissonShtarkovSum a).toReal⁻¹ := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    tiltedPoissonLaw_apply, cappedPoissonMass_zero, one_div, ENNReal.toReal_inv]

theorem tiltedPoissonLaw_nonzero_le (a : ℝ≥0) :
    (tiltedPoissonLaw a).toMeasure {0}ᶜ ≤ ENNReal.ofReal (a : ℝ) := by
  have hpos : 0 < (poissonShtarkovSum a).toReal :=
    ENNReal.toReal_pos (poissonShtarkovSum_ne_zero a) (poissonShtarkovSum_ne_top a)
  have hlim : (poissonShtarkovSum a).toReal ≤ Real.exp a := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (poissonShtarkovSum_le_exp a)
  have hi : Real.exp (-(a : ℝ)) ≤ (poissonShtarkovSum a).toReal⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hlim
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toReal, ← measureReal_def]
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ, tiltedPoissonLaw_real_zero]
  linarith [Real.add_one_le_exp (-(a : ℝ))]

/-- Independent tilted counts on the countable alphabet. -/
noncomputable def tiltedCountMeasure (a : ℕ → ℝ≥0) : Measure (ℕ → ℕ) :=
  infinitePi fun j => (tiltedPoissonLaw (a j)).toMeasure

instance tiltedCountMeasure_probability (a : ℕ → ℝ≥0) :
    IsProbabilityMeasure (tiltedCountMeasure a) := by
  unfold tiltedCountMeasure
  infer_instance

theorem tiltedCountMeasure_independent (a : ℕ → ℝ≥0) :
    iIndepFun (fun (j : ℕ) (y : ℕ → ℕ) => y j) (tiltedCountMeasure a) := by
  exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

/-- The actual independent count law has only finitely many occupied symbols
almost surely for every summable cap sequence. -/
theorem tiltedCountMeasure_ae_eventually_zero (a : ℕ → ℝ≥0)
    (ha : Summable fun j => (a j : ℝ)) :
    ∀ᵐ y ∂tiltedCountMeasure a, ∀ᶠ j : ℕ in atTop, y j = 0 := by
  let S (j : ℕ) : Set (ℕ → ℕ) := (fun y => y j) ⁻¹' ({0} : Set ℕ)ᶜ
  have hS (j : ℕ) : tiltedCountMeasure a (S j) ≤ ENNReal.ofReal (a j : ℝ) := by
    change tiltedCountMeasure a ((fun y : ℕ → ℕ => y j) ⁻¹' ({0} : Set ℕ)ᶜ) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _).compl,
      tiltedCountMeasure, infinitePi_map_eval]
    exact tiltedPoissonLaw_nonzero_le _
  have hfinite : (∑' j, tiltedCountMeasure a (S j)) ≠ ∞ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun j => (a j).property) ha
    apply ne_of_lt ((ENNReal.tsum_le_tsum hS).trans_lt ?_)
    exact heq.symm.trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfinite] with y hy
  filter_upwards [hy] with j hj
  simpa [S] using hj

/-- In particular the sum of the independent tilted counts is finite almost surely. -/
theorem tiltedCountMeasure_ae_finite_total (a : ℕ → ℝ≥0)
    (ha : Summable fun j => (a j : ℝ)) :
    ∀ᵐ y ∂tiltedCountMeasure a, (∑' j, (y j : ℝ≥0∞)) < ∞ := by
  filter_upwards [tiltedCountMeasure_ae_eventually_zero a ha] with y hy
  obtain ⟨M, hM⟩ := eventually_atTop.mp hy
  rw [tsum_eq_sum (s := Finset.range M) (fun j hj => by
    rw [hM j (by simpa [Finset.mem_range] using hj)]
    simp)]
  exact ENNReal.sum_lt_top.mpr (fun j _ => ENNReal.natCast_lt_top _)

private theorem poisson_raw_max {cap s : ℝ≥0} (hs : s ≤ cap) (k : ℕ) :
    Real.exp (-(s : ℝ)) * (s : ℝ)^k ≤
      Real.exp (-((min (k : ℝ≥0) cap : ℝ≥0) : ℝ)) * ((min (k : ℝ≥0) cap : ℝ≥0) : ℝ)^k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_min, NNReal.coe_zero, neg_zero, Real.exp_zero, pow_zero, mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.property)
  rcases eq_or_lt_of_le s.property with hz | hs₀
  · have hz' : (s : ℝ) = 0 := hz.symm
    simp only [hz', zero_pow hk, mul_zero]
    positivity
  let x := (s : ℝ)
  let r := ((min (k : ℝ≥0) cap : ℝ≥0) : ℝ)
  have hx : 0 < x := hs₀
  have hc : 0 < (cap : ℝ) := hx.trans_le hs
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hr : 0 < r := lt_min (by exact hk₀) hc
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne'] at hlog
  have hstep : (k : ℝ)*(x/r - 1) ≤ x-r := by
    by_cases hkr : (k : ℝ≥0) ≤ cap
    · have he : r = (k : ℝ) := by
        dsimp only [r]
        rw [min_eq_left hkr]
        exact NNReal.coe_natCast k
      rw [← he]
      have hn : r ≠ 0 := hr.ne'
      field_simp <;> ring_nf <;> rfl
    · have he : r = (cap : ℝ) := by
        dsimp only [r]
        rw [min_eq_right (le_of_not_ge hkr)]
      have hxr : x ≤ r := he.symm ▸ hs
      have hrk : r ≤ (k : ℝ) := min_le_left _ _
      have hmult := mul_le_mul_of_nonpos_right hrk (sub_nonpos.mpr hxr)
      have heq : x/r-1 = (x-r)/r := by rw [sub_div, div_self hr.ne']
      rw [heq, ← mul_div_assoc]
      exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hmult)
  have hrate : -x+(k : ℝ)*Real.log x ≤ -r+(k : ℝ)*Real.log r := by
    linarith only [(mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)).trans hstep]
  change Real.exp (-x)*x^k ≤ Real.exp (-r)*r^k
  have h := Real.exp_le_exp.mpr hrate
  rwa [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hx, Real.exp_log hr] at h

/-- The clipped parameter is a maximizer over the actual scalar Poisson laws. -/
theorem poissonMeasure_singleton_le_cappedPoissonMass {cap s : ℝ≥0} (hs : s ≤ cap) (k : ℕ) :
    poissonMeasure s {k} ≤ cappedPoissonMass cap k := by
  rw [cappedPoissonMass, poissonMeasure_singleton, poissonMeasure_singleton]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (poisson_raw_max hs k)
    (Nat.cast_nonneg _))

theorem cappedPoissonMass_eq_iSup (cap : ℝ≥0) (k : ℕ) :
    cappedPoissonMass cap k = ⨆ s : {s : ℝ≥0 // s ≤ cap}, poissonMeasure s {k} := by
  apply le_antisymm
  · exact le_iSup (fun s : {s : ℝ≥0 // s ≤ cap} => poissonMeasure s {k})
      ⟨min (k : ℝ≥0) cap, min_le_right _ _⟩
  · exact iSup_le fun s => poissonMeasure_singleton_le_cappedPoissonMass s.property k

/-- Exact point probabilities of the independent tilted count law. -/
theorem tiltedCountMeasure_singleton (a : ℕ → ℝ≥0) (y : ℕ → ℕ) :
    tiltedCountMeasure a {y} = ∏' j, cappedPoissonMass (a j) (y j) / poissonShtarkovSum (a j) := by
  rw [tiltedCountMeasure, infinitePi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), tiltedPoissonLaw_apply]

open Lean in
run_cmd do
  for result in #[``cappedPoissonMass, ``poissonShtarkovSum, ``one_le_poissonShtarkovSum,
      ``poissonShtarkovSum_le_exp, ``poissonShtarkovSum_product, ``tiltedPoissonLaw,
      ``tiltedPoissonLaw_nonzero_le, ``tiltedCountMeasure, ``tiltedCountMeasure_independent, ``tiltedCountMeasure_ae_eventually_zero,
      ``tiltedCountMeasure_ae_finite_total, ``poissonMeasure_singleton_le_cappedPoissonMass,
      ``cappedPoissonMass_eq_iSup, ``tiltedCountMeasure_singleton] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
