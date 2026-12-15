import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NormalizedEntropyPrior
import Mathlib.Probability.Moments.Variance

/-! Product-prior concentration and normalization error for the entropy converse. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Chebyshev for the sum of the actual independent prior coordinates, with exact variance `d*Var`. -/
theorem entropyPrior_sum_centered_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) (d : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin d => μ).real
      {x | a ≤ |∑ i : Fin d, (f (x i)-(∫ z, f z ∂μ))|} ≤ (d : ℝ)*variance f μ/a^2 := by
  let μd := Measure.pi fun _ : Fin d => μ
  let F (i : Fin d) (x : Fin d → Ω) := f (x i)
  let X (x : Fin d → Ω) := ∑ i : Fin d, F i x
  let e := ∫ z, f z ∂μ
  have hF (i : Fin d) : MemLp (F i) 2 μd := hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hX : MemLp X 2 μd := memLp_finsetSum Finset.univ fun i _ => hF i
  have hE (i : Fin d) : (∫ x, F i x ∂μd) = e := by
    have hpi := measurePreserving_eval (fun _ : Fin d => μ) i
    unfold e
    rw [← hpi.map_eq]
    exact (integral_map hpi.measurable.aemeasurable (by rw [hpi.map_eq]; exact hf.aestronglyMeasurable)).symm
  have he : (∫ z, X z ∂μd) = (d : ℝ)*e := by
    unfold X
    rw [integral_finsetSum _ (fun i _ => (hF i).integrable (by norm_num))]
    simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : variance X μd = (d : ℝ)*variance f μ := by
    have hfun : X = ∑ i : Fin d, F i := by ext x; simp [X, Finset.sum_apply]
    rw [hfun]
    exact (variance_sum_pi (fun _ : Fin d => hf)).trans (by simp [nsmul_eq_mul])
  have hset : {x : Fin d → Ω | a ≤ |∑ i : Fin d, (f (x i)-e)|} =
      {x | a ≤ |X x-(∫ z, X z ∂μd)|} := by
    ext x
    simp only [Set.mem_ofPred, X, F, he, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Measure.pi fun _ : Fin d => μ) = μd from rfl, hset]
  have hb := meas_ge_le_variance_div_sq hX ha
  rw [hvar] at hb
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (variance_nonneg f μ)) (sq_nonneg a)))

private theorem entropy_abs_log_mass_ratio {W M : ℝ} (hW : 0 < W) (hM : 0 < M) (h : M ≤ 2*W) :
    |Real.log (W/M)| ≤ (2/M)*|W-M| := by
  rcases le_total M W with hMW | hWM
  · have hlog : 0 ≤ Real.log (W/M) := Real.log_nonneg ((one_le_div hM).mpr hMW)
    rw [abs_of_nonneg hlog, abs_of_nonneg (sub_nonneg.mpr hMW)]
    refine (Real.log_le_sub_one_of_pos (div_pos hW hM)).trans ?_
    rw [show W/M-1 = (W-M)/M by field_simp [hM.ne']]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have := mul_nonneg (sub_nonneg.mpr hMW) (inv_nonneg.mpr hM.le)
    nlinarith
  · have hlog : Real.log (W/M) ≤ 0 :=
      Real.log_nonpos (div_nonneg hW.le hM.le) ((div_le_one hM).mpr hWM)
    rw [abs_of_nonpos hlog, abs_of_nonpos (sub_nonpos.mpr hWM), neg_sub,
      show -Real.log (W/M) = Real.log (M/W) by rw [Real.log_div hW.ne' hM.ne', Real.log_div hM.ne' hW.ne']; ring]
    refine (Real.log_le_sub_one_of_pos (div_pos hM hW)).trans ?_
    rw [show M/W-1 = (M-W)/W by field_simp [hW.ne']]
    have hr : 1/W ≤ 2/M := (div_le_div_iff₀ hW hM).mpr (by linarith)
    exact (show (M-W)/W = (1/W)*(M-W) by ring).trans_le
      (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hWM))

/-- Explicit absolute control of the empirical entropy error on the
usual half-mass event. The `log w` contribution has no growing factor `M/S`. -/
theorem entropyNormalizedAugmentedShannon_abs_sub_center_le {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (x : Fin d → ℝ≥0) {M : ℝ} (hM : 0 < M) (meanF : ℝ)
    (hmass : |(entropyAugmentedTotal w x : ℝ)-M| ≤ M/2) :
    let S : ℝ := (d+1 : ℕ)
    let W := (entropyAugmentedTotal w x : ℝ)
    let Δ := W-M
    let F := ∑ i : Fin d, ((x i : ℝ)*Real.log (x i)-meanF)
    |M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
        entropyNormalizedPriorCenter d w M meanF| ≤
      |Δ|/S * (2+|Real.log w|+2*(d : ℝ)*|meanF|/M) + 2*|F|/S := by
  intro S W Δ F
  have hS : 0 < S := by unfold S; positivity
  have hW : 0 < W := entropyAugmentedTotal_pos hw x
  have hM2 : M ≤ 2*W := by linarith [(abs_le.mp hmass).1]
  have hMw : M/W ≤ 2 := (div_le_iff₀ hW).mpr hM2
  have hwW : (w : ℝ)/W ≤ 1 := (div_le_one hW).mpr (by
    unfold W entropyAugmentedTotal
    rw [NNReal.coe_add, NNReal.coe_sum]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _))
  have hInv : W⁻¹ ≤ 2/M := by
    rw [← one_div]
    exact (div_le_div_iff₀ hW hM).mpr (by linarith)
  have he := entropyNormalizedAugmentedShannon_sub_center hw x hM meanF
  change M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
    entropyNormalizedPriorCenter d w M meanF =
    M/S * Real.log (W/M) + Δ/S * ((w : ℝ)/W) * Real.log w - (M/W)*F/S +
      (Δ/W)*(d : ℝ)*meanF/S at he
  rw [he, sub_eq_add_neg]
  have ht₁ : |M/S * Real.log (W/M)| ≤ |Δ|/S*2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hM.le hS.le)]
    refine (mul_le_mul_of_nonneg_left (entropy_abs_log_mass_ratio hW hM hM2)
      (div_nonneg hM.le hS.le)).trans_eq ?_
    unfold Δ
    field_simp [hM.ne', hS.ne']
  have ht₂ : |Δ/S * ((w : ℝ)/W) * Real.log w| ≤ |Δ|/S*|Real.log w| := by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hS.le,
      abs_of_nonneg (div_nonneg w.coe_nonneg hW.le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hS.le) hwW) (abs_nonneg _)
  have ht₃ : |-(M/W*F/S)| ≤ 2*|F|/S := by
    rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hS.le, abs_of_nonneg (div_nonneg hM.le hW.le)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMw (abs_nonneg _)) hS.le
  have ht₄ : |Δ/W*(d : ℝ)*meanF/S| ≤ |Δ|/S*(2*(d : ℝ)*|meanF|/M) := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    simp only [abs_div, abs_mul, abs_of_nonneg hW.le, abs_of_nonneg hS.le, abs_of_nonneg hd]
    calc
      _ ≤ (|Δ| * (2/M) * (d : ℝ) * |meanF|)/S := by
        have hh := mul_le_mul_of_nonneg_left hInv (abs_nonneg Δ)
        simp only [div_eq_mul_inv] at hh ⊢
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) (abs_nonneg _))
          (inv_nonneg.mpr hS.le)
      _ = _ := by ring
  let U := M/S * Real.log (W/M)
  let V := Δ/S * ((w : ℝ)/W) * Real.log w
  let R := -(M/W*F/S)
  let T := Δ/W*(d : ℝ)*meanF/S
  change |U+V+R+T| ≤ _
  have ht : |U+V+R+T| ≤ |U|+|V|+|R|+|T| :=
    (abs_add_le (U+V+R) T).trans (add_le_add
      ((abs_add_le (U+V) R).trans (add_le_add (abs_add_le U V) le_rfl)) le_rfl)
  refine ht.trans ?_
  unfold U V R T
  nlinarith only [ht₁, ht₂, ht₃, ht₄]

/-- The normalized entropy target is close to its deterministic center except
on the two centered-sum tail events, whose probabilities have exact Chebyshev bounds. -/
theorem entropyNormalizedAugmentedShannon_target_tail {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 μ)
    (hF : MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 μ)
    {M bW bF : ℝ} (hM : 0 < M) (hbW : 0 < bW) (hbF : 0 < bF) (hb : bW ≤ M/2)
    (hcenter : (w : ℝ)+(d : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂μ) = M) :
    let S := ((d+1 : ℕ) : ℝ)
    let meanF := ∫ y : ℝ≥0, (y : ℝ)*Real.log y ∂μ
    let D := bW/S * (2+|Real.log w|+2*(d : ℝ)*|meanF|/M) + 2*bF/S
    (Measure.pi fun _ : Fin d => μ).real {x | D <
      |M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
        entropyNormalizedPriorCenter d w M meanF|} ≤
      (d : ℝ)*variance (fun y : ℝ≥0 => (y : ℝ)) μ/bW^2 +
      (d : ℝ)*variance (fun y : ℝ≥0 => (y : ℝ)*Real.log y) μ/bF^2 := by
  intro S meanF D
  let y : ℝ≥0 → ℝ := fun z => z
  let f : ℝ≥0 → ℝ := fun z => (z : ℝ)*Real.log z
  let mean := ∫ z, y z ∂μ
  let Werr : Set (Fin d → ℝ≥0) := {x | bW ≤ |∑ i : Fin d, (y (x i)-mean)|}
  let Ferr : Set (Fin d → ℝ≥0) := {x | bF ≤ |∑ i : Fin d, (f (x i)-meanF)|}
  let μd := Measure.pi (fun _ : Fin d => μ)
  have hS : 0 < S := by unfold S; positivity
  have hcent (x : Fin d → ℝ≥0) : (entropyAugmentedTotal w x : ℝ)-M = ∑ i : Fin d, (y (x i)-mean) := by
    unfold entropyAugmentedTotal y mean
    rw [NNReal.coe_add, NNReal.coe_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [hcenter]
  have hgood (x : Fin d → ℝ≥0) (hxW : x ∉ Werr) (hxF : x ∉ Ferr) :
      |M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
        entropyNormalizedPriorCenter d w M meanF| ≤ D := by
    have hwerr : |(entropyAugmentedTotal w x : ℝ)-M| ≤ bW := by
      rw [hcent]
      exact (lt_of_not_ge hxW).le
    have hferr : |∑ i : Fin d, ((x i : ℝ)*Real.log (x i)-meanF)| ≤ bF := (lt_of_not_ge hxF).le
    refine (entropyNormalizedAugmentedShannon_abs_sub_center_le hw x hM meanF (hwerr.trans hb)).trans ?_
    change |(entropyAugmentedTotal w x : ℝ)-M|/S * (2+|Real.log w|+2*(d : ℝ)*|meanF|/M) +
      2 * |∑ i : Fin d, ((x i : ℝ)*Real.log (x i)-meanF)|/S ≤ D
    unfold D
    exact add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwerr hS.le) (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hferr (by norm_num)) hS.le)
  have hsub : {x | D < |M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
      entropyNormalizedPriorCenter d w M meanF|} ⊆ Werr ∪ Ferr := by
    intro x hx
    contrapose! hx
    exact not_lt_of_ge (hgood x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)))
  have hW := entropyPrior_sum_centered_tail μ y hμ d hbW
  have hF' := entropyPrior_sum_centered_tail μ f hF d hbF
  exact ((measureReal_mono (μ := μd) hsub).trans (measureReal_union_le _ _)).trans (add_le_add hW hF')

run_cmd do
  for declaration in #[``entropyPrior_sum_centered_tail,
      ``entropyNormalizedAugmentedShannon_abs_sub_center_le,
      ``entropyNormalizedAugmentedShannon_target_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
