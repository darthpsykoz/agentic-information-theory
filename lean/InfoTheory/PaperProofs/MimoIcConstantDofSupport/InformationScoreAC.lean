import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DensityMajorant

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory InformationTheory Filter Set Real
open scoped ENNReal Topology

/-- A nonnegative log-majorant of the likelihood ratio at scale δ. -/
def scoreMajorant {X : Type*} [MeasurableSpace X] (P Q : Measure X) (δ : ℝ) (x : X) : ℝ :=
  Real.log (max 1 ((P.rnDeriv Q x).toReal / δ))

theorem scoreMajorant_measurable {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (δ : ℝ) : Measurable (scoreMajorant P Q δ) := by
  unfold scoreMajorant
  fun_prop

theorem scoreMajorant_nonneg {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (δ : ℝ) (x : X) : 0 ≤ scoreMajorant P Q δ x := by
  apply Real.log_nonneg
  exact le_max_left _ _

theorem scoreMajorant_exp {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (δ : ℝ) (hδ : 0 < δ) (x : X) :
    Real.exp (scoreMajorant P Q δ x + Real.log δ) =
      max δ (P.rnDeriv Q x).toReal := by
  rw [Real.exp_add, scoreMajorant, Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)),
    Real.exp_log hδ, max_mul_of_nonneg _ _ hδ.le]
  simp [div_mul_cancel₀ _ hδ.ne']

theorem scoreMajorant_exp_le {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (δ : ℝ) (hδ : 0 < δ) (x : X) :
    Real.exp (scoreMajorant P Q δ x + Real.log δ) ≤ δ + (P.rnDeriv Q x).toReal := by
  rw [scoreMajorant_exp P Q δ hδ]
  exact max_le (le_add_of_nonneg_right ENNReal.toReal_nonneg) (le_add_of_nonneg_left hδ.le)

theorem scoreMajorant_measure_le {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (δ : ℝ) (hδ : 0 < δ) (hPQ : P ≪ Q) :
    P ≤ Q.withDensity (fun x => ENNReal.ofReal (Real.exp (scoreMajorant P Q δ x + Real.log δ))) := by
  calc
    P = Q.withDensity (P.rnDeriv Q) := (Measure.withDensity_rnDeriv_eq P Q hPQ).symm
    _ ≤ _ := by
      apply withDensity_mono
      filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
      rw [scoreMajorant_exp P Q δ hδ]
      calc
        P.rnDeriv Q x = ENNReal.ofReal (P.rnDeriv Q x).toReal := (ENNReal.ofReal_toReal hx).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- The untruncated majorant has exponential moment at most 1 + δ. -/
theorem scoreMajorant_exp_moment {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (δ : ℝ) (hδ : 0 < δ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (scoreMajorant P Q δ x + Real.log δ)) ∂Q) ≤
      ENNReal.ofReal δ + 1 := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal δ + P.rnDeriv Q x ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
      calc
        _ ≤ ENNReal.ofReal (δ + (P.rnDeriv Q x).toReal) :=
          ENNReal.ofReal_le_ofReal (scoreMajorant_exp_le P Q δ hδ x)
        _ = _ := by rw [ENNReal.ofReal_add hδ.le, ENNReal.ofReal_toReal hx]; exact ENNReal.toReal_nonneg
    _ = ENNReal.ofReal δ + (∫⁻ x, P.rnDeriv Q x ∂Q) := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by
      gcongr
      simpa using (Measure.lintegral_rnDeriv_le (μ := P) (ν := Q))

/-- Truncating the majorant and subtracting δ yields a normalized score. -/
theorem scoreMajorant_trunc_moment {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (min (scoreMajorant P Q δ x) (n : ℝ) + Real.log δ - δ)) ∂Q) ≤ 1 := by
  have hm : Real.exp (-δ) * (δ + 1) ≤ 1 := by
    rw [Real.exp_neg]
    have he := Real.add_one_le_exp δ
    have hp := Real.exp_pos δ
    rw [inv_mul_eq_div, div_le_one hp]
    exact he
  have hconst : ENNReal.ofReal (Real.exp (-δ)) * (ENNReal.ofReal δ + 1) ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hδ.le (by norm_num),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-δ)) *
        ENNReal.ofReal (Real.exp (scoreMajorant P Q δ x + Real.log δ)) ∂Q := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (Real.exp (min (scoreMajorant P Q δ x) (n : ℝ) + Real.log δ - δ)) ≤ ENNReal.ofReal (Real.exp (-δ)) * ENNReal.ofReal (Real.exp (scoreMajorant P Q δ x + Real.log δ))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have := min_le_left (scoreMajorant P Q δ x) (n : ℝ)
      linarith
    _ ≤ ENNReal.ofReal (Real.exp (-δ)) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (scoreMajorant P Q δ x + Real.log δ)) ∂Q) := by
      rw [lintegral_const_mul _ (((scoreMajorant_measurable P Q δ).add_const _).exp.ennreal_ofReal)]
    _ ≤ ENNReal.ofReal (Real.exp (-δ)) * (ENNReal.ofReal δ + 1) := by
      gcongr
      exact scoreMajorant_exp_moment P Q δ hδ
    _ ≤ 1 := hconst

/-- Uniform bounds on bounded truncations control the full nonnegative integral. -/
theorem integrable_of_bounded_truncations {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (g : X → ℝ) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (C : ℝ)
    (hbound : ∀ n : ℕ, (∫ x, min (g x) (n : ℝ) ∂P) ≤ C) :
    Integrable g P ∧ (∫ x, g x ∂P) ≤ C := by
  let f : ℕ → X → ℝ := fun n x => min (g x) n
  have hfm (n : ℕ) : Measurable (f n) := hg.min measurable_const
  have hf0 (n : ℕ) (x : X) : 0 ≤ f n x := le_min (hg0 x) (Nat.cast_nonneg n)
  have hfi (n : ℕ) : Integrable (f n) P := by
    apply Integrable.of_bound (hfm n).aestronglyMeasurable (n : ℝ)
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 n x)] using min_le_right (g x) (n : ℝ)
  have ht : ∀ x, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (g x)) := by
    intro x
    have hev : ∀ᶠ n : ℕ in atTop, f n x = g x := by
      obtain ⟨N,hN⟩ := exists_nat_gt (g x)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : g x ≤ (n : ℝ) := le_trans hN.le (Nat.cast_le.mpr hn)
      exact min_eq_left this
    exact tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
  have hlim : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (f n x) ∂P) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂P)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; exact (hfm n).ennreal_ofReal.aemeasurable
    · filter_upwards with x a b hab
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hab))
    · filter_upwards with x
      exact ENNReal.continuous_ofReal.tendsto (g x) |>.comp (ht x)
  have hupper : (∫⁻ x, ENNReal.ofReal (g x) ∂P) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto hlim
    filter_upwards with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (Filter.Eventually.of_forall (hf0 n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hi : Integrable g P := (lintegral_ofReal_ne_top_iff_integrable
    hg.aestronglyMeasurable (Filter.Eventually.of_forall hg0)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg0)] at hupper
  have hC : 0 ≤ C := le_trans (integral_nonneg (hf0 0)) (hbound 0)
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hupper

/-- A normalized information score for absolutely continuous probability measures. -/
theorem exists_information_score_of_ac {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (r : ℝ) (hr : ENNReal.ofReal r < klDiv P Q) (hac : P ≪ Q) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f P ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q) ≤ 1 ∧ r < ∫ x, f x ∂P := by
  classical
  by_cases hr0 : r < 0
  · refine ⟨fun _ => 0, measurable_const, integrable_const _, ?_, ?_⟩ <;> simp [hr0]
  have hr0' : 0 ≤ r := le_of_not_gt hr0
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (r + δ) < klDiv P Q := by
    by_cases htop : klDiv P Q = ∞
    · refine ⟨1, by norm_num, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hreal : r < (klDiv P Q).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hr0' htop).mp hr
      refine ⟨((klDiv P Q).toReal - r) / 2, by linarith, ?_⟩
      apply (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr
      linarith
  obtain ⟨δ, hδ0, hδkl⟩ := hδ
  let g := scoreMajorant P Q δ
  let f : ℕ → X → ℝ := fun n x => min (g x) n + Real.log δ - δ
  have hgm : Measurable g := scoreMajorant_measurable P Q δ
  have hg0 : ∀ x, 0 ≤ g x := scoreMajorant_nonneg P Q δ
  have htrunc (n : ℕ) : Integrable (fun x => min (g x) (n : ℝ)) P := by
    apply Integrable.of_bound (hgm.min measurable_const).aestronglyMeasurable (n : ℝ)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hfm (n : ℕ) : Measurable (f n) := (hgm.min measurable_const).add_const _ |>.sub_const _
  have hfi (n : ℕ) : Integrable (f n) P := ((htrunc n).add (integrable_const _)).sub (integrable_const _)
  have hformula (n : ℕ) : (∫ x, f n x ∂P) =
      (∫ x, min (g x) (n : ℝ) ∂P) + Real.log δ - δ := by
    have ha := integral_add (htrunc n) (integrable_const (Real.log δ))
    have hb := integral_sub ((htrunc n).add (integrable_const (Real.log δ))) (integrable_const δ)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, probReal_univ, one_smul] at ha hb
    dsimp [f]
    linarith

  by_cases hfound : ∃ n, r < ∫ x, f n x ∂P
  · obtain ⟨n, hn⟩ := hfound
    exact ⟨f n, hfm n, hfi n, scoreMajorant_trunc_moment P Q δ hδ0 n, hn⟩
  · have hbound (n : ℕ) : (∫ x, min (g x) (n : ℝ) ∂P) ≤ r + δ - Real.log δ := by
      have hn : (∫ x, f n x ∂P) ≤ r := le_of_not_gt (fun h => hfound ⟨n,h⟩)
      rw [hformula] at hn
      linarith
    obtain ⟨hgi,hgint⟩ := integrable_of_bounded_truncations P g hgm hg0 _ hbound
    have hmaj := klDiv_le_density_majorant P Q (fun x => g x + Real.log δ)
      (hgi.add (integrable_const _)) (scoreMajorant_measure_le P Q δ hδ0 hac)
    have hgi' : (∫ x, g x + Real.log δ ∂P) ≤ r + δ := by
      rw [integral_add hgi (integrable_const _)]
      simp
      linarith
    exact False.elim ((not_lt_of_ge (hmaj.trans (ENNReal.ofReal_le_ofReal hgi'))) hδkl)

open Lean in
run_cmd do
  for decl in #[``scoreMajorant_measurable, ``scoreMajorant_nonneg, ``scoreMajorant_exp,
      ``scoreMajorant_exp_le, ``scoreMajorant_measure_le, ``scoreMajorant_exp_moment, ``scoreMajorant_trunc_moment, ``integrable_of_bounded_truncations, ``exists_information_score_of_ac] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
