import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.UniformSeedCompletion

/-! A bounded transposition variance estimate for uniform sampling without
replacement, using the first-draw conditioning law. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem completionGiven_ae_support (U : Finset V) {k : ℕ} (hk₀ : 0 < k)
    {a : V} (ha : a ∈ U) :
    ∀ᵐ S ∂completionGiven U k {a}, S ⊆ U ∧ S.card = k := by
  classical
  have haU : ({a} : Finset V) ⊆ U := Finset.singleton_subset_iff.mpr ha
  have hAk : ({a} : Finset V).card ≤ k := by simpa using Nat.succ_le_of_lt hk₀
  rw [completionGiven, if_pos ⟨haU,hAk⟩, Measure.uniformOfFinset, ae_finsetSum_measure_iff]
  intro S hS
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1)

private theorem completionGiven_mean_swap {U : Finset V} {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ U.card)
    (f : Finset V → ℝ) (d : ℝ) {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (h : ∀ S ⊆ U, S.card = k → |f ((Equiv.finsetCongr (Equiv.swap a b)) S)-f S| ≤ d) :
    |(∫ S, f S ∂completionGiven U k {b})-(∫ S, f S ∂completionGiven U k {a})| ≤ d := by
  let A := completionGiven U k {a}
  let B := completionGiven U k {b}
  letI : IsProbabilityMeasure A := completionGiven_probability U hk {a}
  have hA := completionGiven_ae_support U hk₀ ha
  rw [← completionGiven_swap U hk₀ ha hb,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  calc
    _ ≤ ∫ S, |f ((Equiv.finsetCongr (Equiv.swap a b)) S)-f S| ∂A := abs_integral_le_integral_abs
    _ ≤ ∫ _S, d ∂A := integral_mono_ae Integrable.of_finite Integrable.of_finite
      (hA.mono fun S hS => h S hS.1 hS.2)
    _ = d := by simp

private theorem sampleByFirstDraw_variance (U : Finset V) {k : ℕ} (hk₀ : 0 < k)
    (hk : k ≤ U.card) (f : Finset V → ℝ) :
    let P := completionSample U k
    let m := ∫ S, f S ∂P
    let c (a : V) := ∫ S, f S ∂completionGiven U k {a}
    variance f P = (∑ a ∈ U, (variance f (completionGiven U k {a})+(c a-m)^2))/U.card := by
  intro P m c
  letI : IsProbabilityMeasure P := completionSample_probability U hk
  have hmean : m = (∑ a ∈ U, c a)/U.card := completionSample_integral_firstDraw U hk₀ hk f
  have hN : (0 : ℝ) < U.card := by exact_mod_cast (hk₀.trans_le hk)
  have hsum : (∑ a ∈ U, c a) = m*U.card := (eq_div_iff hN.ne').mp hmean |>.symm
  let f₂ (S) := (f S)^2
  let d (a : V) := ∫ S, f₂ S ∂completionGiven U k {a}
  have hVar : variance f P = (∑ a ∈ U,d a)/U.card-m^2 := by
    rw [variance_eq_sub (completion_memLp_two f)]
    change (∫ S, f₂ S ∂P)-m^2 = _
    rw [show (∫ S, f₂ S ∂P) = _ from completionSample_integral_firstDraw U hk₀ hk f₂]
  have hsingle (a : V) :
      variance f (completionGiven U k {a})+(c a-m)^2 = d a-2*m*c a+m^2 := by
    letI := completionGiven_probability U hk {a}
    rw [variance_eq_sub (completion_memLp_two f)]
    change d a-(c a)^2+(c a-m)^2 = d a-2*m*c a+m^2
    ring
  rw [hVar, Finset.sum_congr rfl (fun a _ => hsingle a), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, nsmul_eq_mul]
  apply (eq_div_iff hN.ne').mpr
  rw [sub_mul, div_mul_cancel₀ _ hN.ne']
  ring

/-- A statistic changing by at most (d) under any transposition has variance
at most (k d^2) under the actual uniform (k)-subset. -/
theorem completionSample_variance_le_swaps (U : Finset V) {k : ℕ} (hk : k ≤ U.card)
    (f : Finset V → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ S ⊆ U, S.card = k → ∀ a ∈ U, ∀ b ∈ U,
      |f ((Equiv.finsetCongr (Equiv.swap a b)) S)-f S| ≤ d) :
    variance f (completionSample U k) ≤ (k : ℝ)*d^2 := by
  induction k generalizing U f with
  | zero =>
    rw [completionSample, Finset.powersetCard_zero, Measure.uniformOfFinset]
    simp
  | succ k ih =>
    have hk₀ : 0 < k+1 := Nat.succ_pos k
    let P := completionSample U (k+1)
    let m := ∫ S, f S ∂P
    let c (a : V) := ∫ S, f S ∂completionGiven U (k+1) {a}
    have hN : (0 : ℝ) < U.card := by exact_mod_cast (hk₀.trans_le hk)
    have hmean : m = (∑ a ∈ U, c a)/U.card := completionSample_integral_firstDraw U hk₀ hk f
    have hdiff (a : V) (ha : a ∈ U) (b : V) (hb : b ∈ U) : |c b-c a| ≤ d :=
      completionGiven_mean_swap hk₀ hk f d ha hb (fun S hSU hS => h S hSU hS a ha b hb)
    have hcenter (a : V) (ha : a ∈ U) : |c a-m| ≤ d := by
      have hL : c a-d ≤ m := by
        rw [hmean, le_div_iff₀ hN, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun b hb => by linarith [(abs_le.mp (hdiff a ha b hb)).1]
      have hR : m ≤ c a+d := by
        rw [hmean, div_le_iff₀ hN, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun b hb => by linarith [(abs_le.mp (hdiff a ha b hb)).2]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcond (a : V) (ha : a ∈ U) :
        variance f (completionGiven U (k+1) {a}) ≤ (k : ℝ)*d^2 := by
      let W := U \ {a}
      let f' (T : Finset V) := f (T ∪ {a})
      have hAk : ({a} : Finset V).card ≤ k+1 := by simpa
      have hAU : ({a} : Finset V) ⊆ U := Finset.singleton_subset_iff.mpr ha
      have hW : k ≤ W.card := by
        change k ≤ (U \ {a}).card
        rw [Finset.card_sdiff_of_subset hAU, Finset.card_singleton]
        omega
      rw [completionGiven_eq_map U {a} hAU hAk, Finset.card_singleton, Nat.add_sub_cancel,
        variance_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
      apply ih W hW f'
      intro S hSW hS b hb e he
      have hSU : S ∪ {a} ⊆ U := Finset.union_subset (hSW.trans Finset.sdiff_subset) hAU
      have haS : a ∉ S := fun h => (Finset.mem_sdiff.mp (hSW h)).2 (Finset.mem_singleton_self _)
      have hSc : (S ∪ {a}).card = k+1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr haS),
          Finset.card_singleton, hS]
      have hb' := Finset.mem_sdiff.mp hb
      have he' := Finset.mem_sdiff.mp he
      have hab : a ≠ b := fun hab => hb'.2 (by simp [hab])
      have hae : a ≠ e := fun hae => he'.2 (by simp [hae])
      have hmap : (Equiv.finsetCongr (Equiv.swap b e)) (S ∪ {a}) =
          (Equiv.finsetCongr (Equiv.swap b e)) S ∪ {a} := by
        simp [Equiv.finsetCongr_apply, Finset.map_union, Equiv.swap_apply_of_ne_of_ne hab hae]
      have h' := h (S ∪ {a}) hSU hSc b hb'.1 e he'.1
      rw [hmap] at h'
      exact h'
    have hv : variance f P = (∑ a ∈ U, (variance f (completionGiven U (k+1) {a})+(c a-m)^2))/U.card :=
      sampleByFirstDraw_variance U hk₀ hk f
    rw [show variance f (completionSample U (k+1)) = variance f P from rfl, hv]
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ ∑ _a ∈ U, (((k : ℝ)+1)*d^2) := by
        apply Finset.sum_le_sum
        intro a ha
        have hsq : (c a-m)^2 ≤ d^2 := by
          rw [← sq_abs (c a-m)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcenter a ha) _
        linarith only [hcond a ha,hsq]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_succ]; ring

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``completionSample_variance_le_swaps
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "completionSample_variance_le_swaps depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
