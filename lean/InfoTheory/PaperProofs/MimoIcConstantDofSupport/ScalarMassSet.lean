import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarDigitDimension

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A common lower ball-mass bound on a positive-mass Borel set, along the
specified sequence of radii. -/
theorem scalar_exact_positive_mass_set (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β s : ℝ) (hβ : IsExactDimensional (scalarVectorLaw μ) β) (hs : β < s) :
    ∃ (N : ℕ) (A : Set ℝ), MeasurableSet A ∧ 0 < μ A ∧
      ∀ x ∈ A, ∀ n ≥ N, ENNReal.ofReal ((1 / ((n : ℝ) + 2)) ^ s) ≤
        μ (Metric.ball x (1 / ((n : ℝ) + 2))) := by
  let e : ℝ → (Fin 1 → ℝ) := fun x _ => x
  have he : Measurable e := by dsimp [e]; fun_prop
  let ν := scalarVectorLaw μ
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hb : 0 ≤ β := exactDimension_nonneg hβ
  have hs0 : 0 < s := hb.trans_lt hs
  obtain ⟨B,R,hB,hR,hmeasure,hpower⟩ :=
    exactDimension_large_power_set (μ := ν) (q₁ := β - 1) (q₂ := s) (η := 1/2)
      hβ hs0 (by linarith) hs (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hR
  refine ⟨N, e ⁻¹' B, he hB, ?_, ?_⟩
  · have hm : μ (e ⁻¹' B) = ν B := (Measure.map_apply he hB).symm
    rw [hm]
    have hmpos : 0 < (ν B).toReal := by linarith
    exact (ENNReal.toReal_pos_iff.mp hmpos).1
  · intro x hx n hn
    let r : ℝ := 1 / ((n : ℝ) + 2)
    have hr : 0 < r := by dsimp [r]; positivity
    have hle : r ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show N + 1 ≤ n + 2 by omega)
    have hrR : r < R := hle.trans_lt hN
    have hp := (hpower (e x) hx r ⟨hr,hrR⟩).1
    have hp' : ENNReal.ofReal (r ^ s) ≤ ν (dimensionBall (e x) r) := by
      calc
        _ ≤ ENNReal.ofReal ((ν (dimensionBall (e x) r)).toReal) := ENNReal.ofReal_le_ofReal hp
        _ = _ := ENNReal.ofReal_toReal (measure_ne_top ν _)
    have hball : e ⁻¹' dimensionBall (e x) r = Metric.ball x r := by
      ext y
      simp [dimensionBall, realCoordinateDistance, e, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs, Metric.mem_ball, Real.dist_eq]
    rw [show ν (dimensionBall (e x) r) = μ (e ⁻¹' dimensionBall (e x) r) from
      Measure.map_apply he (dimensionBall_measurable _ _), hball] at hp'
    exact hp'

/-- A finite 2r-separated collection of centers with ball mass at least m
has cardinality times m at most one. -/
theorem scalar_disjoint_ball_packing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C : Finset ℝ) (r : ℝ) (m : ℝ≥0∞)
    (hm : ∀ x ∈ C, m ≤ μ (Metric.ball x r))
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r + r ≤ dist x y) :
    (C.card : ℝ≥0∞) * m ≤ 1 := by
  have hdisj : ((C : Finset ℝ) : Set ℝ).PairwiseDisjoint (fun x => Metric.ball x r) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (hsep x hx y hy hxy)
  have hsum := sum_measure_le_measure_univ (μ := μ) (s := C)
    (t := fun x => Metric.ball x r) (fun _ _ => measurableSet_ball.nullMeasurableSet) hdisj.aedisjoint
  have hlow : (∑ x ∈ C, m) ≤ ∑ x ∈ C, μ (Metric.ball x r) :=
    Finset.sum_le_sum (fun x hx => hm x hx)
  simpa [Finset.sum_const, nsmul_eq_mul] using hlow.trans hsum

/-- The common positive-mass set also satisfies the uniform packing bound
at each prescribed radius. -/
theorem scalar_exact_mass_and_packing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β s : ℝ) (hβ : IsExactDimensional (scalarVectorLaw μ) β) (hs : β < s) :
    ∃ (N : ℕ) (A : Set ℝ), MeasurableSet A ∧ 0 < μ A ∧
      ∀ n ≥ N, let r : ℝ := 1 / ((n : ℝ) + 2)
        (∀ x ∈ A, ENNReal.ofReal (r ^ s) ≤ μ (Metric.ball x r)) ∧
        (∀ C : Finset ℝ, (∀ x ∈ C, x ∈ A) →
          (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r + r ≤ dist x y) →
          (C.card : ℝ≥0∞) * ENNReal.ofReal (r ^ s) ≤ 1) := by
  obtain ⟨N,A,hA,hpos,hball⟩ := scalar_exact_positive_mass_set μ β s hβ hs
  refine ⟨N,A,hA,hpos,?_⟩
  intro n hn
  refine ⟨fun x hx => hball x hx n hn, ?_⟩
  intro C hCA hsep
  exact scalar_disjoint_ball_packing μ C _ _ (fun x hx => hball x (hCA x hx) n hn) hsep

open Lean in
run_cmd do
  for decl in #[``scalar_exact_positive_mass_set, ``scalar_disjoint_ball_packing, ``scalar_exact_mass_and_packing] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
