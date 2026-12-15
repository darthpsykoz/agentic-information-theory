import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology Function

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- A product of independent exponential scores has expectation at most one
when each coordinate has exponential moment at most one. -/
theorem iid_exp_moment {X : Type} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (f : X → ℝ) (hf : Measurable f)
    (he : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q ≤ 1) (n : ℕ) :
    ∫⁻ x : Fin n → X, ENNReal.ofReal (Real.exp (∑ i, f (x i)))
      ∂(Measure.pi (fun _ : Fin n => Q)) ≤ 1 := by
  let g : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)
  have hid : iIndepFun (fun i : Fin n => fun x : Fin n → X => g (x i))
      (Measure.pi (fun _ : Fin n => Q)) := iIndepFun_pi (fun _ => hg.aemeasurable)
  have hh := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i : Fin n => fun x : Fin n → X => g (x i)) hid
    (fun i => hg.comp (measurable_pi_apply i))
  have hfactors (i : Fin n) : (∫⁻ x : Fin n → X, g (x i)
      ∂(Measure.pi (fun _ : Fin n => Q))) = ∫⁻ x, g x ∂Q := by
    rw [← lintegral_map hg (measurable_pi_apply i), Measure.pi_map_eval]
    simp
  have hexp (x : Fin n → X) : ENNReal.ofReal (Real.exp (∑ i, f (x i))) = ∏ i, g (x i) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  simp_rw [hexp]
  rw [hh]
  simp_rw [hfactors]
  exact Finset.prod_le_one (fun _ _ => he)

/-- Exponential Markov bound for the finite threshold event. -/
theorem iid_threshold_Q {X : Type} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (f : X → ℝ) (hf : Measurable f)
    (he : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q ≤ 1) (n : ℕ) (r : ℝ) :
    (Measure.pi (fun _ : Fin n => Q)).real {x | (n : ℝ) * r ≤ ∑ i, f (x i)} ≤
      Real.exp (-(n : ℝ) * r) := by
  let μ := Measure.pi (fun _ : Fin n => Q)
  let F : (Fin n → X) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (∑ i, f (x i)))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * r))
  have hF : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.measurable_exp.comp
    exact Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
  have hc : c ≠ 0 := by simp [c, Real.exp_pos]
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {x : Fin n → X | (n : ℝ) * r ≤ ∑ i, f (x i)} ⊆ {x | c ≤ F x} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  have hbound : μ {x | (n : ℝ) * r ≤ ∑ i, f (x i)} ≤ c⁻¹ := by
    calc
      _ ≤ μ {x | c ≤ F x} := measure_mono hsub
      _ ≤ (∫⁻ x, F x ∂μ) / c := meas_ge_le_lintegral_div hF.aemeasurable hc hct
      _ ≤ 1 / c := by gcongr; exact iid_exp_moment Q f hf he n
      _ = c⁻¹ := one_div c
  have hh := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc) hbound
  simpa [measureReal_def, μ, c, Real.exp_neg, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

/-- Under the source law the probability of falling below a strict mean threshold tends to zero. -/
theorem iid_threshold_P {X : Type} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f) (hi : Integrable f P)
    (r : ℝ) (hr : r < ∫ x, f x ∂P) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => P)).real
      {x | ∑ i, f (x i) < (n : ℝ) * r}) atTop (𝓝 0) := by
  let μ := Measure.infinitePi (fun _ : ℕ => P)
  let Z : ℕ → (ℕ → X) → ℝ := fun i ω => f (ω i)
  have hZ (i : ℕ) : Measurable (Z i) := hf.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : μ.map (Z i) = P.map f := by
    rw [show Z i = f ∘ (fun ω : ℕ → X => ω i) from rfl,
      ← Measure.map_map hf (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hI : Integrable (Z 0) μ := by
    apply (integrable_map_measure (g := f) hf.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
    rw [Measure.infinitePi_map_eval]
    exact hi
  have hInd : Pairwise ((· ⟂ᵢ[μ] ·) on Z) := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) (fun _ => hf)
    exact fun i j hij => h.indepFun hij
  have hId (i : ℕ) : IdentDistrib (Z i) (Z 0) μ μ :=
    ⟨(hZ i).aemeasurable, (hZ 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hmean : (∫ ω, Z 0 ω ∂μ) = ∫ x, f x ∂P := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  have hs := strong_law_ae_real Z hI hInd hId
  rw [hmean] at hs
  let A (n : ℕ) : Set (ℕ → X) := {ω | (∑ i ∈ Finset.range n, f (ω i)) < (n : ℝ) * r}
  have hmeas (n : ℕ) : MeasurableSet (A n) := by
    exact measurableSet_lt (Finset.measurable_sum _ (fun i _ => hZ i)) measurable_const
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ A n ↔ ω ∈ (∅ : Set (ℕ → X)) := by
    filter_upwards [hs] with ω hω
    have hlarge : ∀ᶠ n : ℕ in atTop, r < (∑ i ∈ Finset.range n, Z i ω) / n :=
      hω.eventually (lt_mem_nhds hr)
    filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn0
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [Set.mem_empty_iff_false, iff_false, A, Set.mem_setOf_eq, not_lt]
    simpa [Z, mul_comm] using ((lt_div_iff₀ hpos).mp hn).le
  have hlim : Tendsto (fun n : ℕ => μ (A n)) atTop (𝓝 0) := by
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := μ) (A := ∅) MeasurableSet.empty hmeas hae
  have hreal : Tendsto (fun n : ℕ => (μ (A n)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  convert hreal using 1
  funext n
  have hproj : μ.map (fun ω : ℕ → X => fun i : Fin n => ω i.val) =
      Measure.pi (fun _ : Fin n => P) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hS : MeasurableSet {x : Fin n → X | ∑ i, f (x i) < (n : ℝ) * r} :=
    measurableSet_lt (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))) measurable_const
  rw [measureReal_def, ← hproj, Measure.map_apply (by fun_prop) hS]
  congr 2
  ext ω
  simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range n, if h : i < n then f (ω i) else 0) =
      ∑ i ∈ Finset.range n, f (ω i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rw [hsum]

/-- Independent threshold test with vanishing source error and an exponential
bound on its probability under the reference product law. -/
theorem iid_threshold {X : Type} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → ℝ)
    (hf : Measurable f) (hi : Integrable f P)
    (he : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q ≤ 1)
    (r : ℝ) (hr : r < ∫ x, f x ∂P) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ S : Set (Fin n → X), MeasurableSet S ∧
      (Measure.pi (fun _ : Fin n => P)).real Sᶜ < ε ∧
      (Measure.pi (fun _ : Fin n => Q)).real S ≤ Real.exp (-(n : ℝ) * r) := by
  have hp := iid_threshold_P P f hf hi r hr
  filter_upwards [hp.eventually (gt_mem_nhds hε)] with n hn
  refine ⟨{x | (n : ℝ) * r ≤ ∑ i, f (x i)}, ?_, ?_, iid_threshold_Q Q f hf he n r⟩
  · exact measurableSet_le measurable_const (Finset.measurable_sum _
      (fun i _ => hf.comp (measurable_pi_apply i)))
  · simpa only [Set.compl_setOf, not_le] using hn

open Lean in
run_cmd do
  for decl in #[``iid_exp_moment, ``iid_threshold_Q, ``iid_threshold_P, ``iid_threshold] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
