import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The parameters of the two-ended pair alignment, including its tangent bound. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

noncomputable def pairRoot : ℝ := (Real.sqrt 5 - 1) / 8
noncomputable def pairGain : ℝ := pairRoot^2 / (1 + 2*pairRoot^2)
noncomputable def pairAlpha : ℝ := 2*pairRoot / ((1 + 8*pairRoot)*(1 + 2*pairRoot^2)^2)
noncomputable def pairYmax : ℝ := pairGain / (1 - pairAlpha)

noncomputable def pairScale (y : ℝ) : ℝ := y / (1 - 2*y)
noncomputable def pairCost (y : ℝ) : ℝ := Real.sqrt (pairScale y) + 4*pairScale y

private theorem sqrt_five_bounds : 2.2360679 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360680 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem pairRoot_pos : 0 < pairRoot := by
  unfold pairRoot
  linarith [sqrt_five_bounds.1]

theorem pairGain_exact :
    pairRoot + 4*pairRoot^2 = 1/4 ∧ pairGain = (13 - 4*Real.sqrt 5)/178 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · unfold pairRoot
    nlinarith
  · have hD : 0 < 1 + 2*pairRoot^2 := by positivity
    unfold pairGain
    rw [div_eq_iff hD.ne']
    have hz : pairRoot^2 = (3-Real.sqrt 5)/32 := by unfold pairRoot; nlinarith
    rw [hz]
    nlinarith

theorem pairAlpha_exact :
    pairAlpha = 64*(Real.sqrt 5 - 1)/(Real.sqrt 5 * (19-Real.sqrt 5)^2) := by
  have hz : pairRoot^2 = (3-Real.sqrt 5)/32 := by
    unfold pairRoot
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  unfold pairAlpha
  rw [hz, show 1 + 8*pairRoot = Real.sqrt 5 by unfold pairRoot; ring,
    show 1 + 2*((3-Real.sqrt 5)/32) = (19-Real.sqrt 5)/16 by ring]
  unfold pairRoot
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hD : 19 - Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_bounds.2]
  field_simp [hs.ne', hD] <;> ring

private theorem pairAlpha_tight : 0.125888 < pairAlpha ∧ pairAlpha < 0.125889 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hc : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  have he : Real.sqrt 5 * (19 - Real.sqrt 5)^2 = 366*Real.sqrt 5 - 190 := by
    nlinarith
  have hpos : 0 < 366*Real.sqrt 5 - 190 := by linarith [sqrt_five_bounds.1]
  rw [pairAlpha_exact, he]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith [sqrt_five_bounds.1, sqrt_five_bounds.2]
  · rw [div_lt_iff₀ hpos]
    linarith [sqrt_five_bounds.1, sqrt_five_bounds.2]

theorem pairScalarBounds :
    0.12588 < pairAlpha ∧ pairAlpha < 0.12589 ∧
      0.02278 < pairGain ∧ pairGain < 0.02279 ∧ pairGain/pairAlpha < 0.181 ∧
      pairYmax < 0.02607 := by
  obtain ⟨hal, hau⟩ := pairAlpha_tight
  have hrl : 0.02278 < pairGain := by rw [pairGain_exact.2]; linarith [sqrt_five_bounds.2]
  have hru : pairGain < 0.022785 := by rw [pairGain_exact.2]; linarith [sqrt_five_bounds.1]
  refine ⟨by linarith, by linarith, hrl, by linarith, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith : 0 < pairAlpha)]
    linarith
  · unfold pairYmax
    rw [div_lt_iff₀ (by linarith : 0 < 1 - pairAlpha)]
    linarith

/-- Outward-rounded cutoff constants in Theorems 3 and 4 and Lemma 12(4). -/
theorem pairCutoffBounds :
    (1 - pairGain)/2 = (165+4*Real.sqrt 5)/356 ∧
    (165+4*Real.sqrt 5)/356 < 0.488608 ∧ 0.01139 < pairGain/2 ∧
    1 - (1 + pairGain)/3 = (343+4*Real.sqrt 5)/534 ∧
    (343+4*Real.sqrt 5)/534 < 0.659072 ∧
    1 - (1 + pairGain)/4 = (521+4*Real.sqrt 5)/712 ∧
    (521+4*Real.sqrt 5)/712 < 0.744304 := by
  rw [pairGain_exact.2]
  refine ⟨by ring, by linarith [sqrt_five_bounds.2], by linarith [sqrt_five_bounds.2],
    by ring, by linarith [sqrt_five_bounds.2], by ring, by linarith [sqrt_five_bounds.2]⟩

private theorem pairScale_at_gain : pairScale pairGain = pairRoot ^ 2 := by
  have hD : 0 < 1 + 2*pairRoot^2 := by positivity
  unfold pairScale pairGain
  have he : 1 - 2*(pairRoot^2 / (1 + 2*pairRoot^2)) = 1/(1 + 2*pairRoot^2) := by
    field_simp [hD.ne']
    ring
  rw [he]
  field_simp [hD.ne']

theorem pairCost_at_gain : pairCost pairGain = 1/4 := by
  unfold pairCost
  rw [pairScale_at_gain, Real.sqrt_sq pairRoot_pos.le]
  exact pairGain_exact.1

private noncomputable def inverseSlope (z : ℝ) := (1 + 8*z)*(1 + 2*z^2)^2/(2*z)

private theorem inverseSlope_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt inverseSlope ((1 + 2*z^2)*(-1 + 6*z^2 + 64*z^3)/(2*z^2)) z := by
  have h₁ := ((hasDerivAt_id z).const_mul (8 : ℝ)).const_add (1 : ℝ)
  have h₂ := (((hasDerivAt_id z).pow 2).const_mul (2 : ℝ)).const_add (1 : ℝ)
  convert (h₁.mul (h₂.pow 2)).div ((hasDerivAt_id z).const_mul (2 : ℝ))
    (by simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hz).ne') using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hz.ne']
    ring

private theorem inverseSlope_antitone : AntitoneOn inverseSlope (Set.Ioc 0 0.18) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · intro z hz
    exact (inverseSlope_deriv hz.1).continuousAt.continuousWithinAt
  · intro z hz
    exact (inverseSlope_deriv (interior_subset hz).1).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz' : z ∈ Set.Ioc (0 : ℝ) 0.18 := interior_subset hz
    rw [(inverseSlope_deriv hz'.1).deriv]
    have h₂ := pow_le_pow_left₀ hz'.1.le hz'.2 2
    have h₃ := pow_le_pow_left₀ hz'.1.le hz'.2 3
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)

private theorem pairCost_deriv {y : ℝ} (hy : 0 < y) (hy₁ : y < 1/2) :
    HasDerivAt pairCost (inverseSlope (Real.sqrt (pairScale y))) y := by
  have hd : 0 < 1 - 2*y := by linarith
  have hp : 0 < pairScale y := div_pos hy hd
  have hz := Real.sqrt_pos.mpr hp
  have hs := Real.sq_sqrt hp.le
  have h := (hasDerivAt_id y).div
    (((hasDerivAt_id y).const_mul (2 : ℝ)).const_sub (1 : ℝ)) (by simpa using hd.ne')
  have he : 1 + 2*Real.sqrt (pairScale y)^2 = 1/(1 - 2*y) := by
    rw [hs, pairScale]
    field_simp [hd.ne']
    ring
  have hscale : HasDerivAt pairScale (1/(1-2*y)^2) y := by
    convert h using 1
    · funext w
      rfl
    · simp only [id_eq]
      ring
  convert (hscale.sqrt hp.ne').add (hscale.const_mul 4) using 1
  · rfl
  · unfold inverseSlope
    rw [he]
    field_simp [hd.ne', hz.ne']
    ring

theorem pairCost_deriv_at_gain : deriv pairCost pairGain = 1/pairAlpha := by
  have hb := pairScalarBounds
  rw [(pairCost_deriv (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.1])).deriv,
    pairScale_at_gain, Real.sqrt_sq pairRoot_pos.le]
  unfold inverseSlope pairAlpha
  rw [one_div_div]

theorem pairCost_concave : ConcaveOn ℝ (Set.Icc 0 pairYmax) pairCost := by
  have hY := pairScalarBounds.2.2.2.2.2
  have hden (y : ℝ) (hy : y ∈ Set.Icc 0 pairYmax) : 0 < 1 - 2*y := by linarith [hy.2]
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · unfold pairCost pairScale
    have h : ContinuousOn (fun y : ℝ => y / (1 - 2*y)) (Set.Icc 0 pairYmax) :=
      continuousOn_id.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        (fun y hy => (hden y hy).ne')
    exact h.sqrt.add (continuousOn_const.mul h)
  · rw [interior_Icc]
    intro y hy
    exact (pairCost_deriv hy.1 (by linarith [hy.2])).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    have hx' : x < 1/2 := by linarith [hx.2]
    have hy' : y < 1/2 := by linarith [hy.2]
    rw [(pairCost_deriv hx.1 hx').deriv, (pairCost_deriv hy.1 hy').deriv]
    have hroot (v : ℝ) (hv : v ∈ Set.Ioo 0 pairYmax) :
        Real.sqrt (pairScale v) ∈ Set.Ioc (0 : ℝ) 0.18 := by
      have hd : 0 < 1 - 2*v := by linarith [hv.2]
      refine ⟨Real.sqrt_pos.mpr (div_pos hv.1 hd), ?_⟩
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 0.18), pairScale, div_le_iff₀ hd]
      linarith [hv.2]
    apply inverseSlope_antitone (hroot x hx) (hroot y hy) (Real.sqrt_le_sqrt ?_)
    unfold pairScale
    rw [div_le_div_iff₀ (by linarith : 0 < 1-2*x) (by linarith : 0 < 1-2*y)]
    linarith

theorem pairCost_tangent {y : ℝ} (hy : y ∈ Set.Icc 0 pairYmax) :
    pairCost y ≤ 1/4 + (y-pairGain)/pairAlpha := by
  have hb := pairScalarBounds
  have hr : 0 < pairGain := by linarith [hb.2.2.1]
  have ha : 0 < pairAlpha := by linarith [hb.1]
  have hrY : pairGain ∈ Set.Icc 0 pairYmax := by
    refine ⟨hr.le, ?_⟩
    unfold pairYmax
    rw [le_div_iff₀ (by linarith [hb.2.1] : 0 < 1 - pairAlpha)]
    nlinarith
  rcases lt_trichotomy y pairGain with hlt | rfl | hgt
  · have h := pairCost_concave.deriv_le_slope hy hrY hlt
      (pairCost_deriv hr (by linarith [hb.2.2.2.1])).differentiableAt
    rw [pairCost_deriv_at_gain, slope_def_field, pairCost_at_gain, le_div_iff₀ (sub_pos.mpr hlt)] at h
    nlinarith [show (y-pairGain)/pairAlpha = -(1/pairAlpha)*(pairGain-y) by ring]
  · rw [pairCost_at_gain, sub_self, zero_div, add_zero]
  · have h := pairCost_concave.slope_le_deriv hrY hy hgt
      (pairCost_deriv hr (by linarith [hb.2.2.2.1])).differentiableAt
    rw [pairCost_deriv_at_gain, slope_def_field, pairCost_at_gain, div_le_iff₀ (sub_pos.mpr hgt)] at h
    nlinarith [show (y-pairGain)/pairAlpha = (1/pairAlpha)*(y-pairGain) by ring]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
