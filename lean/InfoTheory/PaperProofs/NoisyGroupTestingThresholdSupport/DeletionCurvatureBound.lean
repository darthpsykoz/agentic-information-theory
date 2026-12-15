import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionClipping

/-! Scalar bounds for the second derivative of the optimized deletion objective. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem expRatio_increasing :
    MonotoneOn (fun x : ℝ => x/(1-Real.exp (-x))) (Ioi 0) := by
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => x/(1-Real.exp (-x)))
        ((1-(1+x)*Real.exp (-x))/(1-Real.exp (-x))^2) x := by
    have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h := (((hasDerivAt_neg x).exp).const_sub (1 : ℝ))
    convert (hasDerivAt_id x).div h (sub_pos.mpr he).ne' using 1
    · rfl
    · simp only [id_eq]
      ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun _ hx => (hd hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(hd hx').deriv]
  apply div_nonneg _ (sq_nonneg _)
  have he : (1+x)*Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp x])
  linarith

/-- The scalar estimates used in the negative Schur-complement curvature. -/
theorem deletionCurvature_factors {x a M : ℝ} (hx : x ∈ Icc (Real.log 2) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    let v := a*Real.exp (-x)
    let r := v/(1-v)
    let g := -Real.log (1-v)
    a/(1-a) ≤ M+r →
    0 < M ∧ 0 < r ∧ 0 < g ∧
      0 ≤ 1+r-r/g ∧ 1+r-r/g ≤ r ∧
      r^2/M ≤ 1/4 ∧ x*(1+r) < 7/4 := by
  intro v r g hM
  have hx₀ : 0 < x := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hx.1
  have hq : Real.exp (-x) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg hx.1)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hv : 0 < v := mul_pos ha.1 (Real.exp_pos _)
  have hv₁ : v ≤ a/2 := by
    change a*Real.exp (-x) ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hq) ha.1.le
  have hv₂ : v < 1 := hv₁.trans_lt (by linarith [ha.2])
  have hr : 0 < r := div_pos hv (sub_pos.mpr hv₂)
  have hr₁ : r ≤ a/(2-a) := by
    change v/(1-v) ≤ _
    apply (div_le_div_iff₀ (sub_pos.mpr hv₂) (by linarith [ha.2])).mpr
    nlinarith only [hv₁]
  have hg₁ : v ≤ g := by linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hv₂)]
  have hg : 0 < g := hv.trans_le hg₁
  have hg₂ : g ≤ r := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hv₂))
    rw [Real.log_inv] at h
    change -Real.log (1-v) ≤ v/(1-v)
    convert h using 1
    field_simp [show 1-v ≠ 0 by linarith]
    ring
  have hrv : r/v = 1+r := by
    dsimp only [r]
    field_simp [hv.ne', (sub_pos.mpr hv₂).ne']
    ring
  have hrg : 1 ≤ r/g := (le_div_iff₀ hg).mpr (by simpa using hg₂)
  have hrg' : r/g ≤ 1+r := hrv ▸ div_le_div_of_nonneg_left hr.le hv hg₁
  have hM₁ : a/(2*(1-a)) ≤ M := by
    have hm : a/(1-a)-a/(2-a) ≤ M := by linarith
    have h1 : a/(2-a) ≤ a/(2*(1-a)) :=
      div_le_div_of_nonneg_left ha.1.le (mul_pos (by norm_num) (sub_pos.mpr ha.2)) (by linarith [ha.1])
    have h2 : a/(1-a) = 2*(a/(2*(1-a))) := by
      field_simp [(sub_pos.mpr ha.2).ne']
    linarith
  have hMpos : 0 < M := (div_pos ha.1 (mul_pos (by norm_num) (sub_pos.mpr ha.2))).trans_le hM₁
  have hM₂ : 4*r^2 ≤ M := by
    calc
      _ ≤ 4*(a/(2-a))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr₁ _) (by norm_num)
      _ ≤ a/(2*(1-a)) := by
        apply (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ha.2))).mpr
        have h : 0 < (2-a)^2 := sq_pos_of_ne_zero (by linarith [ha.2])
        apply le_of_mul_le_mul_right _ h
        calc
          _ = 8*a^2*(1-a) := by
            field_simp [show 2-a ≠ 0 from (show 0 < 2-a by linarith [ha.2]).ne']
            ring
          _ ≤ _ := by nlinarith [mul_nonneg ha.1.le (sq_nonneg (3*a-2))]
      _ ≤ _ := hM₁
  have hratio : r^2/M ≤ 1/4 := (div_le_iff₀ hMpos).mpr (by linarith)
  have hvq : v < Real.exp (-x) := mul_lt_of_lt_one_left (Real.exp_pos _) ha.2
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrr : 1+r = 1/(1-v) := by
    dsimp only [r]
    field_simp [(sub_pos.mpr hv₂).ne']
    ring
  have hxr : x*(1+r) < 7/4 := by
    calc
      _ = x/(1-v) := by rw [hrr]; simp [div_eq_mul_inv]
      _ < x/(1-Real.exp (-x)) := div_lt_div_of_pos_left hx₀ (sub_pos.mpr he) (by linarith)
      _ ≤ (1 : ℝ)/(1-Real.exp (-1)) := expRatio_increasing hx₀ (Set.mem_Ioi.mpr zero_lt_one) hx.2
      _ < _ := by
        have hE : (7 : ℝ)/3 < Real.exp 1 := (by norm_num : (7 : ℝ)/3 < 2.7182818283).trans Real.exp_one_gt_d9
        have hInv : Real.exp (-1) < 3/7 := by
          rw [Real.exp_neg]
          apply (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
          nlinarith
        apply (div_lt_iff₀ (by linarith : 0 < 1-Real.exp (-1))).mpr
        linarith
  exact ⟨hMpos,hr,hg,by linarith,by linarith,hratio,hxr⟩

/-- The printed Schur-complement expression is strictly negative on the closed
clipping interval. -/
theorem deletionCurvature_expression_neg {x a M : ℝ} (hx : x ∈ Icc (Real.log 2) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    let v := a*Real.exp (-x)
    let r := v/(1-v)
    let g := -Real.log (1-v)
    a/(1-a) ≤ M+r →
    r*(-2+x*(1+r)) + x*r*(1+r-r/g)^2/M < 0 := by
  intro v r g hM
  obtain ⟨hM₀,hr,_,hN₀,hN₁,hM₁,hxr⟩ := deletionCurvature_factors hx ha hM
  have hx₀ : 0 ≤ x := (Real.log_nonneg (by norm_num)).trans hx.1
  have hN : (1+r-r/g)^2/M ≤ 1/4 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hN₀ hN₁ _) hM₀.le).trans hM₁
  calc
    _ = r*(-2+x*(1+r)+x*((1+r-r/g)^2/M)) := by ring
    _ ≤ r*(-2+x*(1+r)+x*(1/4)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN hx₀)) hr.le
    _ < 0 := mul_neg_of_pos_of_neg hr (by linarith [hx.2])

open Lean in
run_cmd do
  for decl in #[``deletionCurvature_factors, ``deletionCurvature_expression_neg] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
