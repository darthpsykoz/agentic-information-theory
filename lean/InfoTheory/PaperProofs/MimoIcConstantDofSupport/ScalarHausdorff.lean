import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarPackingCover

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

/-- Uniform lower mass along a sequence yields finite Hausdorff measure at
the same exponent. -/
theorem scalar_mass_hausdorff_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Set ℝ) (s : ℝ) (hs : 0 < s) (N : ℕ)
    (hm : ∀ n ≥ N, ∀ x ∈ A,
      ENNReal.ofReal ((1 / ((n : ℝ) + 2)) ^ s) ≤ μ (Metric.ball x (1 / ((n : ℝ) + 2)))) :
    Measure.hausdorffMeasure s A ≤ ENNReal.ofReal (4 ^ s) := by
  classical
  let r : ℕ → ℝ := fun n => 1 / (((n + N : ℕ) : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hm' (n : ℕ) : ∀ x ∈ A, ENNReal.ofReal ((r n)^s) ≤ μ (Metric.ball x (r n)) := by
    simpa [r] using hm (n+N) (by omega)
  choose C hc hcost using fun n => scalar_mass_finite_cover_cost μ A (r n) s (hr n) hs (hm' n)
  let ball : ∀ n, ↥(C n) → Set ℝ := fun n z => Metric.ball z.val (r n+r n)
  let rad : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (4 * r n)
  have ht : Tendsto r atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (N+1))
    convert hh using 1
    · ext n
      simp only [r, Function.comp_apply, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring
  have hrad : Tendsto rad atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => 4 * r n) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ht
    have hh := (ENNReal.continuous_ofReal.tendsto 0).comp h4
    change Tendsto (fun n => ENNReal.ofReal (4 * r n)) atTop (𝓝 (ENNReal.ofReal 0)) at hh
    simpa only [rad, ENNReal.ofReal_zero] using hh
  have hdiam (n : ℕ) (z : ↥(C n)) : Metric.ediam (ball n z) ≤ rad n := by
    dsimp [ball,rad]
    rw [← Metric.eball_ofReal]
    calc
      _ ≤ 2 * ENNReal.ofReal (r n + r n) := Metric.ediam_eball_le
      _ = ENNReal.ofReal (4 * r n) := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hcov (n : ℕ) : A ⊆ ⋃ z : ↥(C n), ball n z := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hc n x hx
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  have hsum (n : ℕ) : (∑ z : ↥(C n), (Metric.ediam (ball n z)) ^ s) ≤ ENNReal.ofReal (4 ^ s) := by
    calc
      _ ≤ ∑ _z : ↥(C n), (rad n)^s := Finset.sum_le_sum (fun z _ => ENNReal.rpow_le_rpow (hdiam n z) hs.le)
      _ = (C n).card * ENNReal.ofReal ((4 * r n)^s) := by
        change (∑ _z : ↥(C n), (ENNReal.ofReal (4 * r n))^s) = _
        rw [ENNReal.ofReal_rpow_of_pos (show 0 < 4 * r n by positivity)]
        simp [nsmul_eq_mul]
      _ ≤ _ := hcost n
  have hbound := Measure.hausdorffMeasure_le_liminf_sum s A rad hrad ball
    (Filter.Eventually.of_forall hdiam) (Filter.Eventually.of_forall hcov)
  exact hbound.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hsum))

/-- The lower Hausdorff dimension of a probability measure on the line
is at most its exact local dimension. -/
theorem scalar_exact_hausdorff_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β : ℝ) (hexact : IsExactDimensional (scalarVectorLaw μ) β) :
    lowerHausdorffDim μ ≤ ENNReal.ofReal β := by
  have he : Measurable (fun x : ℝ => fun _ : Fin 1 => x) := by fun_prop
  haveI : IsProbabilityMeasure (scalarVectorLaw μ) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hβ : 0 ≤ β := exactDimension_nonneg hexact
  by_contra hn
  have hlt : ENNReal.ofReal β < lowerHausdorffDim μ := lt_of_not_ge hn
  have hs : ∃ s : ℝ, β < s ∧ ENNReal.ofReal s < lowerHausdorffDim μ := by
    by_cases htop : lowerHausdorffDim μ = ∞
    · refine ⟨β + 1, by linarith, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hl := (ENNReal.ofReal_lt_iff_lt_toReal hβ htop).mp hlt
      refine ⟨(β + (lowerHausdorffDim μ).toReal) / 2, by linarith, ?_⟩
      apply (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr
      linarith
  obtain ⟨s,hβs,hst⟩ := hs
  have hs0 : 0 < s := hβ.trans_lt hβs
  obtain ⟨N,A,hA,hpos,hm⟩ := scalar_exact_positive_mass_set μ β s hexact hβs
  have hμH := scalar_mass_hausdorff_bound μ A s hs0 N (fun n hn x hx => hm x hx n hn)
  have hd : dimH A ≤ ENNReal.ofReal s := by
    have hne : Measure.hausdorffMeasure s A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμH
    let d : ℝ≥0 := ⟨s, hs0.le⟩
    have heq : (d : ℝ≥0∞) = ENNReal.ofReal s := by
      rw [ENNReal.ofReal_eq_coe_nnreal hs0.le]
      rfl
    rw [← heq]
    exact dimH_le_of_hausdorffMeasure_ne_top (d := d) hne
  have hlo : lowerHausdorffDim μ ≤ dimH A := by
    unfold lowerHausdorffDim
    exact iInf_le_of_le A (iInf_le_of_le hA (iInf_le _ hpos))
  exact (not_lt_of_ge (hlo.trans hd)) hst

/-- Feng–Hu and a Hochman lower-Hausdorff bound yield an exact local
scalar dimension no smaller than the prescribed nonnegative t. -/
theorem scalar_digit_exact_lower {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (fenghu : FengHuScalar α)
    (p : Measure α) [IsProbabilityMeasure p] (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (digit : α → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hd : ENNReal.ofReal t ≤ lowerHausdorffDim (digitLaw p ρ digit)) :
    ∃ β : ℝ, IsExactDimensional (scalarVectorLaw (digitLaw p ρ digit)) β ∧ t ≤ β := by
  obtain ⟨β,hβ⟩ := fenghu p ρ hρ digit
  letI : IsProbabilityMeasure (digitLaw p ρ digit) := digitLaw_probability p ρ hρ digit
  have hm : Measurable (fun x : ℝ => fun _ : Fin 1 => x) := by fun_prop
  haveI : IsProbabilityMeasure (scalarVectorLaw (digitLaw p ρ digit)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hb : 0 ≤ β := exactDimension_nonneg hβ
  have hle := hd.trans (scalar_exact_hausdorff_le _ β hβ)
  exact ⟨β,hβ,(ENNReal.ofReal_le_ofReal_iff hb).mp hle⟩

open Lean in
run_cmd do
  for decl in #[``scalar_mass_hausdorff_bound, ``scalar_exact_hausdorff_le, ``scalar_digit_exact_lower] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
