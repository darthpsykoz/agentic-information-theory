import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationShape
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedLaw
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Clipping of the optimized row-deletion objective. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private noncomputable def comparisonPhi (z : ℝ) : ℝ :=
  z*Real.log z - (1-z)*Real.log (1-z)

private theorem comparisonPhi_deriv {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    deriv comparisonPhi z = Real.log z+Real.log (1-z)+2 := by
  have h₁ := Real.hasDerivAt_mul_log hz.1.ne'
  have h₂ := (Real.hasDerivAt_mul_log (sub_pos.mpr hz.2).ne').comp z ((hasDerivAt_id z).const_sub 1)
  have h : HasDerivAt comparisonPhi (Real.log z+Real.log (1-z)+2) z := by
    convert h₁.sub h₂ using 1
    · rfl
    · ring
  exact h.deriv

private theorem comparisonPhi_nonneg {z : ℝ} (hz : z ∈ Icc (1/2 : ℝ) 1) :
    0 ≤ comparisonPhi z := by
  have hc : Continuous comparisonPhi :=
    Real.continuous_mul_log.sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hconc : ConcaveOn ℝ (Icc (1/2 : ℝ) 1) comparisonPhi := by
    apply StrictConcaveOn.concaveOn
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hc.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    have hy₀ : 0 < y := by linarith [hy.1]
    have hy₁ : y < 1 := hy.2
    have h₂ := (Real.hasDerivAt_log hy₀.ne').add
      ((Real.hasDerivAt_log (sub_pos.mpr hy₁).ne').comp y ((hasDerivAt_id y).const_sub 1))
    have hd : HasDerivAt (deriv comparisonPhi) (y⁻¹-(1-y)⁻¹) y := by
      have h₃ : HasDerivAt (fun x => Real.log x+Real.log (1-x)+2) (y⁻¹-(1-y)⁻¹) y := by
        simpa [Function.comp_def, sub_eq_add_neg] using h₂.add_const 2
      apply h₃.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hy₀ hy₁] with v hv
      exact comparisonPhi_deriv hv
    change deriv (deriv comparisonPhi) y < 0
    rw [hd.deriv]
    exact sub_neg.mpr (inv_strictAnti₀ (sub_pos.mpr hy₁) (by linarith [hy.1]))
  obtain ⟨_,hhconc⟩ := hconc
  have h := hhconc (show (1/2 : ℝ) ∈ Icc (1/2 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (1/2 : ℝ) 1 by norm_num)
    (a := 2*(1-z)) (b := 2*z-1) (by linarith [hz.2]) (by linarith [hz.1]) (by ring)
  have h₀ : comparisonPhi (1/2) = 0 := by unfold comparisonPhi; norm_num
  have h₁ : comparisonPhi 1 = 0 := by simp [comparisonPhi]
  have hh : (2*(1-z)) • (1/2 : ℝ)+(2*z-1) • (1 : ℝ) = z := by simp [smul_eq_mul]; ring
  rw [h₀,h₁,hh] at h
  simpa only [smul_zero, add_zero] using h

private noncomputable def deletionRatio (v : ℝ) : ℝ :=
  -(1-v)*Real.log (1-v)/v

private theorem deletionRatio_hasDerivAt {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt deletionRatio ((Real.log (1-v)+v)/v^2) v := by
  have h₁ := (hasDerivAt_id v).const_sub (1 : ℝ)
  have h₂ := (Real.hasDerivAt_log (sub_pos.mpr hv.2).ne').comp v h₁
  convert (h₁.neg.mul h₂).div (hasDerivAt_id v) hv.1.ne' using 1
  · rfl
  · dsimp [id]
    field_simp [hv.1.ne', (sub_pos.mpr hv.2).ne']
    ring

private theorem deletionRatio_anti : AntitoneOn deletionRatio (Ioo (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun _ hv => (deletionRatio_hasDerivAt hv).continuousAt.continuousWithinAt)
    (fun _ hv => (deletionRatio_hasDerivAt (interior_subset hv)).differentiableAt.differentiableWithinAt)
    ?_
  intro v hv
  have hv' := interior_subset hv
  rw [(deletionRatio_hasDerivAt hv').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg v)
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hv'.2)]

private noncomputable def deletionProfile (a x : ℝ) : ℝ :=
  x * -Real.log (1-a*Real.exp (-x))

private theorem deletionProfile_valueRange {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    {x : ℝ} (hx : 0 ≤ x) : a*Real.exp (-x) ∈ Ico (0 : ℝ) 1 := by
  refine ⟨mul_nonneg ha.1 (Real.exp_nonneg _), ?_⟩
  exact (mul_le_of_le_one_right ha.1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans_lt ha.2

private theorem deletionProfile_hasDerivAt {a x : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hx : 0 ≤ x) :
    let v := a*Real.exp (-x)
    HasDerivAt (deletionProfile a) (-Real.log (1-v)-x*(v/(1-v))) x := by
  intro v
  have hv := deletionProfile_valueRange ha hx
  have h₁ := (((hasDerivAt_neg x).exp).const_mul a).const_sub (1 : ℝ)
  have h₂ := (Real.hasDerivAt_log (sub_pos.mpr hv.2).ne').comp x h₁
  convert (hasDerivAt_id x).mul h₂.neg using 1
  · rfl
  · simp only [v, Function.comp_def, id_eq, Pi.neg_apply]
    ring

private theorem deletionProfile_mono {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (deletionProfile a) (Icc 0 (Real.log 2)) := by
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1.le,ha.2⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ hx => (deletionProfile_hasDerivAt ha' hx.1).continuousAt.continuousWithinAt)
    (fun _ hx => (deletionProfile_hasDerivAt ha' (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    ?_
  intro x hx
  rw [interior_Icc] at hx
  let z := Real.exp (-x)
  let v := a*z
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx.1)⟩
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ha.1 hz.1, (deletionProfile_valueRange ha' hx.1.le).2⟩
  have hvz : v ≤ z := mul_le_of_le_one_left hz.1.le ha.2.le
  have hz' : z ∈ Icc (1/2 : ℝ) 1 := by
    refine ⟨?_,hz.2.le⟩
    calc
      _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hx.2.le)
  have hphi := comparisonPhi_nonneg hz'
  have hxρ : x ≤ deletionRatio z := by
    have hl : Real.log z = -x := Real.log_exp _
    apply (le_div_iff₀ hz.1).mpr
    dsimp [comparisonPhi] at hphi
    rw [hl] at hphi
    nlinarith
  have h := hxρ.trans (deletionRatio_anti hv hz hvz)
  have hV : 0 < 1-v := sub_pos.mpr hv.2
  rw [(deletionProfile_hasDerivAt ha' hx.1.le).deriv]
  change 0 ≤ -Real.log (1-v)-x*(v/(1-v))
  apply sub_nonneg.mpr
  have hh := (le_div_iff₀ hv.1).mp h
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hV).mpr
  exact hh.trans_eq (by ring)

private theorem deletionProfile_anti {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (deletionProfile a) (Ici 1) := by
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1.le,ha.2⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun _ hx => (deletionProfile_hasDerivAt ha' (zero_le_one.trans hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (deletionProfile_hasDerivAt ha' (zero_le_one.trans (interior_subset hx))).differentiableAt.differentiableWithinAt)
    ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
  let v := a*Real.exp (-x)
  have hv := deletionProfile_valueRange ha' hx₀
  have hV : 0 < 1-v := sub_pos.mpr hv.2
  have hh : -Real.log (1-v) ≤ v/(1-v) := by
    have hf := Real.log_le_sub_one_of_pos (inv_pos.mpr hV)
    rw [Real.log_inv] at hf
    convert hf using 1
    field_simp [hV.ne']
    ring
  rw [(deletionProfile_hasDerivAt ha' hx₀).deriv]
  change -Real.log (1-v)-x*(v/(1-v)) ≤ 0
  exact sub_nonpos.mpr (hh.trans (le_mul_of_one_le_left (div_nonneg hv.1 hV.le) hx.le))

private theorem deletionProfile_le_clip {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    deletionProfile a x ≤ deletionProfile a (clip x) := by
  by_cases h : a = 0
  · simp [h, deletionProfile]
  · have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ha.1 (Ne.symm h),ha.2⟩
    have hl₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hl₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases hx₁ : x ≤ Real.log 2
    · rw [clip, max_eq_left hx₁, min_eq_right hl₁]
      exact deletionProfile_mono ha' ⟨hx,hx₁⟩ ⟨hl₀,le_rfl⟩ hx₁
    · by_cases hx₂ : x ≤ 1
      · simp [clip, max_eq_right (le_of_not_ge hx₁), min_eq_right hx₂]
      · rw [clip, max_eq_right (le_of_not_ge hx₁), min_eq_left (le_of_not_ge hx₂)]
        exact deletionProfile_anti ha' (Set.mem_Ici.mpr (le_rfl : (1 : ℝ) ≤ 1))
          (Set.mem_Ici.mpr (le_of_not_ge hx₂)) (le_of_not_ge hx₂)

/-- The deletion part of Proposition 4(1), for the optimized objective. -/
theorem rowDeletion_le_clip {θ p x : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 ≤ x) :
    rowDeletion θ p x ≤ rowDeletion θ p (clip x) := by
  have hx' : 0 ≤ clip x := le_min zero_le_one (hx.trans (le_max_right _ _))
  let q := Real.exp (-x)
  let q' := Real.exp (-(clip x))
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  have hq' : q' ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx')⟩
  obtain ⟨s, hs, hmax⟩ := deletionTiltMaximum_attained hθ.1 hθ.2 hp.1 hp.2 hq
  have ha := tiltGain_mem_Ico hp hs
  have h := deletionProfile_le_clip ha hx
  have hden : 0 < θ+s*(1-θ) := add_pos_of_pos_of_nonneg hθ.1
    (mul_nonneg hs.1 (sub_nonneg.mpr hθ.2.le))
  rw [rowDeletion_eq_mul_max hθ.1 hθ.2 hp.1 hp.2 hx, rowDeletion_eq_mul_max hθ.1 hθ.2 hp.1 hp.2 hx', hmax]
  calc
    _ = deletionProfile (tiltGain p s) x/(θ+s*(1-θ)) := by
      unfold deletionProfile logMoment q
      rw [mul_div_assoc, mul_comm (Real.exp (-x))]
    _ ≤ deletionProfile (tiltGain p s) (clip x)/(θ+s*(1-θ)) :=
      div_le_div_of_nonneg_right h hden.le
    _ ≤ _ := by
      have hh := deletionTiltBudget_bounds hθ.1 hθ.2 hp (fun _ : Fin 1 => ⟨q',hq'⟩) hs
      simp only [Fin.sum_univ_one] at hh
      have hhh : logMoment p s q'/(θ+s*(1-θ)) ≤ deletionTiltMaximum θ p q' :=
        (div_le_iff₀ hden).mpr (by rwa [mul_comm])
      unfold deletionProfile
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hx'
      simpa only [logMoment, q', mul_comm (Real.exp (-(clip x)))] using hhh

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``rowDeletion_le_clip
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "rowDeletion_le_clip depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
