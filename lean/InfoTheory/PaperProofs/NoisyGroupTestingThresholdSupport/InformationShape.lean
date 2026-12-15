import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! Calculus for the paper's single-row information function. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

noncomputable def rowInformation (p x : ℝ) : ℝ :=
  binaryEntropy (p + (1 - 2 * p) * Real.exp (-x)) - binaryEntropy p

noncomputable def clip (x : ℝ) : ℝ := min 1 (max (Real.log 2) x)

private noncomputable def observationInput (p x : ℝ) : ℝ :=
  p+(1-2*p)*Real.exp (-x)

private theorem observationInput_mem {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) {x : ℝ}
    (hx : 0 ≤ x) : observationInput p x ∈ Ioo (0 : ℝ) 1 := by
  have hp' : 0 < 1-2*p := by linarith [hp.2]
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hh := mul_le_mul_of_nonneg_left he hp'.le
  dsimp [observationInput]
  constructor
  · exact add_pos_of_pos_of_nonneg hp.1 (mul_nonneg hp'.le (Real.exp_pos _).le)
  · linarith [hp.1]

private theorem observationInput_sub_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    0 < observationInput p x-p := by
  have h : 0 < (1-2*p)*Real.exp (-x) := mul_pos (by linarith [hp.2]) (Real.exp_pos _)
  dsimp [observationInput]
  linarith

private theorem observationInput_half (p : ℝ) : observationInput p (Real.log 2) = 1/2 := by
  unfold observationInput
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  ring

private theorem observationInput_antitone {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    Antitone (observationInput p) := by
  intro a b hab
  change p+(1-2*p)*Real.exp (-b) ≤ p+(1-2*p)*Real.exp (-a)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hab)) (by linarith [hp.2]))

private theorem observationInput_hasDerivAt (p x : ℝ) :
    HasDerivAt (observationInput p) (-(observationInput p x-p)) x := by
  have h₁ := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h₂ := (h₁.const_mul (1-2*p)).const_add p
  convert h₂ using 1
  · rfl
  · dsimp [observationInput]
    ring

private theorem binaryEntropy_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt binaryEntropy (Real.log (1-u)-Real.log u) u := by
  have hl := Real.hasDerivAt_log hu.1.ne'
  have h₁ := (hasDerivAt_neg u).mul hl
  have h₂ := (hasDerivAt_id u).const_sub (1 : ℝ)
  have h₃ := (Real.hasDerivAt_log (sub_pos.mpr hu.2).ne').comp u h₂
  convert h₁.sub (h₂.mul h₃) using 1
  · rfl
  · dsimp [id]
    field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne']
    ring

private noncomputable def informationSlope (p x : ℝ) : ℝ :=
  -(observationInput p x-p)*(Real.log (1-observationInput p x)-Real.log (observationInput p x))

theorem rowInformation_hasDerivAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) {x : ℝ}
    (hx : 0 ≤ x) : HasDerivAt (rowInformation p) (informationSlope p x) x := by
  have h := ((binaryEntropy_hasDerivAt (observationInput_mem hp hx)).comp x
    (observationInput_hasDerivAt p x)).sub_const (binaryEntropy p)
  convert h using 1
  · rfl
  · simp only [informationSlope, mul_comm]

theorem rowInformation_contDiffAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) {x : ℝ}
    (hx : 0 ≤ x) : ContDiffAt ℝ 2 (rowInformation p) x := by
  have hu := observationInput_mem hp hx
  have hU : ContDiffAt ℝ 2 (observationInput p) x := by unfold observationInput; fun_prop
  have hV : ContDiffAt ℝ 2 (fun x => 1-observationInput p x) x := contDiffAt_const.sub hU
  have h := (hU.neg.mul (hU.log hu.1.ne')).sub
    (hV.mul (hV.log (sub_pos.mpr hu.2).ne'))
  exact h.sub (contDiffAt_const (c := binaryEntropy p))

/-- The information part of Proposition 4(1). -/
theorem rowInformation_le_clip {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 ≤ x) :
    rowInformation p x ≤ rowInformation p (clip x) := by
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfirst : MonotoneOn (rowInformation p) (Icc 0 (Real.log 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (rowInformation_hasDerivAt hp hx.1).continuousAt.continuousWithinAt)
    · intro y hy
      rw [interior_Icc] at hy
      exact (rowInformation_hasDerivAt hp hy.1.le).differentiableAt.differentiableWithinAt

    intro y hy
    rw [interior_Icc] at hy
    rw [(rowInformation_hasDerivAt hp hy.1.le).deriv]
    have hU : (1 : ℝ)/2 ≤ observationInput p y := by
      rw [← observationInput_half p]
      exact observationInput_antitone hp hy.2.le
    have hmem := observationInput_mem hp hy.1.le
    have ht : Real.log (1-observationInput p y) ≤ Real.log (observationInput p y) :=
      Real.log_le_log (sub_pos.mpr hmem.2) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (observationInput_sub_pos hp y).le)
      (sub_nonpos.mpr ht)
  have hsecond : AntitoneOn (rowInformation p) (Ici (Real.log 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx =>
      (rowInformation_hasDerivAt hp (hlog0.trans hx)).continuousAt.continuousWithinAt)
    · intro y hy
      rw [interior_Ici] at hy
      exact (rowInformation_hasDerivAt hp (hlog0.trans hy.le)).differentiableAt.differentiableWithinAt

    intro y hy
    rw [interior_Ici] at hy
    have hy₀ : 0 ≤ y := hlog0.trans hy.le
    rw [(rowInformation_hasDerivAt hp hy₀).deriv]
    have hU : observationInput p y ≤ (1 : ℝ)/2 := by
      rw [← observationInput_half p]
      exact observationInput_antitone hp hy.le
    have ht : Real.log (observationInput p y) ≤ Real.log (1-observationInput p y) :=
      Real.log_le_log (observationInput_mem hp hy₀).1 (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (observationInput_sub_pos hp y).le)
      (sub_nonneg.mpr ht)
  by_cases h₁ : x ≤ Real.log 2
  · rw [clip, max_eq_left h₁, min_eq_right hlog1]
    exact hfirst ⟨hx,h₁⟩ ⟨hlog0,le_rfl⟩ h₁
  · by_cases h₂ : x ≤ 1
    · simp [clip, max_eq_right (le_of_not_ge h₁), min_eq_right h₂]
    · rw [clip, max_eq_right (le_of_not_ge h₁), min_eq_left (le_of_not_ge h₂)]
      exact hsecond hlog1 (hlog1.trans (le_of_not_ge h₂)) (le_of_not_ge h₂)

/-- The exact printed second derivative on the clipping interval. -/
theorem rowInformation_deriv2 {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hx : 0 < x) :
    let u := observationInput p x
    deriv (deriv (rowInformation p)) x =
      (u-p)*(Real.log ((1-u)/u)-(u-p)/(u*(1-u))) := by
  intro u
  let u' := -(u-p)
  have hU : HasDerivAt (observationInput p) u' x := observationInput_hasDerivAt p x
  have hmem := observationInput_mem hp hx.le
  have hv : 0 < 1-u := sub_pos.mpr hmem.2
  have h₁ := (Real.hasDerivAt_log hv.ne').comp x (hU.const_sub (1 : ℝ))
  have h₂ := (Real.hasDerivAt_log hmem.1.ne').comp x hU
  have hh := ((hU.sub_const p).neg.mul (h₁.sub h₂))
  have hD : HasDerivAt (informationSlope p)
      ((u-p)*(Real.log ((1-u)/u)-(u-p)/(u*(1-u)))) x := by
    convert hh using 1
    · rfl
    · have hu₀ : 0 < u := hmem.1
      rw [Real.log_div hv.ne' hu₀.ne']
      change (u-p)*(Real.log (1-u)-Real.log u-(u-p)/(u*(1-u))) =
        -u'*(Real.log (1-u)-Real.log u) + -(u-p)*((1-u)⁻¹ * -u' - u⁻¹ * u')
      dsimp only [u']
      field_simp [hv.ne', hu₀.ne']
      ring
  exact (hD.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (rowInformation_hasDerivAt hp hy.le).deriv)).deriv

theorem rowInformation_deriv2_neg {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hx : x ∈ Icc (Real.log 2) 1) :
    deriv (deriv (rowInformation p)) x < 0 := by
  have hpos : 0 < x := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hx.1
  let u := observationInput p x
  have hu : u ∈ Ioo (0 : ℝ) 1 := observationInput_mem hp hpos.le
  have hu₁ : u ≤ 1/2 := (observationInput_antitone hp hx.1).trans_eq (observationInput_half p)
  have he : (1 : ℝ)/3 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three
  have hmore : (1+p)/3 < u := by
    have h := mul_lt_mul_of_pos_left he (show 0 < 1-2*p by linarith [hp.2])
    have hbelow := observationInput_antitone hp hx.2
    dsimp [observationInput, u] at hbelow ⊢
    linarith
  have huP : 0 < u-p := observationInput_sub_pos hp x
  have huV : 0 < 1-u := sub_pos.mpr hu.2
  have hlog : Real.log ((1-u)/u) ≤ (1-2*u)/u := by
    have h := Real.log_le_sub_one_of_pos (div_pos huV hu.1)
    convert h using 1
    field_simp [hu.1.ne']
    ring
  have hf : (1-2*u)/u < (u-p)/(u*(1-u)) := by
    calc
      _ < (u-p)/u := div_lt_div_of_pos_right (by linarith) hu.1
      _ ≤ _ := div_le_div_of_nonneg_left huP.le (mul_pos hu.1 huV)
        (by simpa using mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) hu.1.le) hu.1.le)
  rw [rowInformation_deriv2 hp hpos]
  exact mul_neg_of_pos_of_neg huP (sub_neg.mpr (hlog.trans_lt hf))

/-- The information part of Proposition 4(2), on the exact closed interval. -/
theorem rowInformation_concave {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ContDiffOn ℝ 2 (rowInformation p) (Icc (Real.log 2) 1) ∧
      StrictConcaveOn ℝ (Icc (Real.log 2) 1) (rowInformation p) := by
  have h : ContDiffOn ℝ 2 (rowInformation p) (Icc (Real.log 2) 1) :=
    fun _ hx => (rowInformation_contDiffAt hp ((Real.log_nonneg (by norm_num)).trans hx.1)).contDiffWithinAt
  refine ⟨h, strictConcaveOn_of_deriv2_neg (convex_Icc _ _) h.continuousOn ?_⟩
  intro x hx
  exact rowInformation_deriv2_neg hp (interior_subset hx)

theorem binaryEntropy_eq_binEntropy (u : ℝ) : binaryEntropy u = Real.binEntropy u := by
  simp only [binaryEntropy,Real.binEntropy,Real.log_inv]
  ring

theorem rowInformation_at_balanced (p : ℝ) :
    rowInformation p (Real.log 2) = Real.log 2-binaryEntropy p := by
  have h := observationInput_half p
  change observationInput p (Real.log 2) = 1/2 at h
  change binaryEntropy (observationInput p (Real.log 2)) - binaryEntropy p = _
  rw [h,binaryEntropy_eq_binEntropy (1/2)]
  simpa [one_div] using congrArg (fun z : ℝ => z-binaryEntropy p) Real.binEntropy_two_inv

/-- The information objective is strictly decreasing throughout the clip
interval to the right of its balanced pool size. -/
theorem rowInformation_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    StrictAntiOn (rowInformation p) (Ici (Real.log 2)) := by
  intro x hx y hy hxy
  have hhalf (z : ℝ) (hz : Real.log 2 ≤ z) : observationInput p z ∈ Icc 0 (2⁻¹ : ℝ) :=
    ⟨(observationInput_mem hp ((Real.log_pos (by norm_num)).le.trans hz)).1.le,
      by rw [← one_div,← observationInput_half p]; exact observationInput_antitone hp hz⟩
  have hpos : 0 < 1-2*p := by linarith [hp.2]
  have hlt : observationInput p y < observationInput p x := by
    unfold observationInput
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) hpos) p
  change binaryEntropy (observationInput p y)-binaryEntropy p <
    binaryEntropy (observationInput p x)-binaryEntropy p
  simp_rw [binaryEntropy_eq_binEntropy]
  exact sub_lt_sub_right (Real.binEntropy_strictMonoOn (hhalf y hy) (hhalf x hx) hlt) _

theorem rowInformation_positive {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hx : Real.log 2 ≤ x) : 0 < rowInformation p x := by
  have hu := observationInput_mem hp ((Real.log_pos (by norm_num)).le.trans hx)
  have hpu : p < observationInput p x := by
    unfold observationInput
    linarith only [mul_pos (show 0 < 1-2*p by linarith [hp.2]) (Real.exp_pos (-x))]
  have hux : observationInput p x ≤ (2 : ℝ)⁻¹ := by
    rw [← one_div,← observationInput_half p]
    exact observationInput_antitone hp hx
  change 0 < binaryEntropy (observationInput p x)-binaryEntropy p
  simp_rw [binaryEntropy_eq_binEntropy]
  exact sub_pos.mpr (Real.binEntropy_strictMonoOn
    ⟨hp.1.le,by simpa [one_div] using hp.2.le⟩ ⟨hu.1.le,hux⟩ hpu)

private noncomputable def oddsDifference (u : ℝ) : ℝ :=
  Real.log (1+u)-Real.log (1-u)

private theorem oddsDifference_hasDerivAt {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasDerivAt oddsDifference (2/(1-u^2)) u := by
  have hp : 0 < 1+u := by linarith [hu.1]
  have hm : 0 < 1-u := sub_pos.mpr hu.2
  have h₁ := (Real.hasDerivAt_log hp.ne').comp u ((hasDerivAt_id u).const_add (1 : ℝ))
  have h₂ := (Real.hasDerivAt_log hm.ne').comp u ((hasDerivAt_id u).const_sub (1 : ℝ))
  convert h₁.sub h₂ using 1
  · rfl
  · simp only [one_mul, mul_neg, mul_one, sub_neg_eq_add]
    field_simp [hp.ne',hm.ne',show 1-u^2 ≠ 0 by nlinarith [mul_pos hp hm]]
    ring

private noncomputable def oddsGap (u : ℝ) : ℝ := u/(1-u^2)-oddsDifference u/2

private theorem oddsGap_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < oddsGap u := by
  have hD (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivAt oddsGap (2*t^2/(1-t^2)^2) t := by
    have ht' : 1-t^2 ≠ 0 := by nlinarith [mul_pos (by linarith [ht.1] : 0 < 1+t) (sub_pos.mpr ht.2)]
    have hd := ((hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_sub (1 : ℝ)) ht').sub
      ((oddsDifference_hasDerivAt ht).div_const 2)
    convert hd using 1
    · rfl
    · norm_num [Pi.pow_apply, id_eq]
      field_simp
      <;> ring
  have hmono : StrictMonoOn oddsGap (Ico (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ico] at hx
    rw [(hD x ⟨hx.1.le,hx.2⟩).deriv]
    have hden : 0 < 1-x^2 := by nlinarith [mul_pos (by linarith [hx.1] : 0 < 1+x) (sub_pos.mpr hx.2)]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hx.1)) (sq_pos_of_pos hden)
  have hz : oddsGap 0 = 0 := by simp [oddsGap,oddsDifference]
  rw [← hz]
  exact hmono ⟨le_rfl,zero_lt_one⟩ ⟨hu.1.le,hu.2⟩ hu.1

private noncomputable def initialSparsityGap (u : ℝ) : ℝ :=
  u*oddsDifference u/4 - (Real.log 2-binaryEntropy ((1-u)/2))

private theorem initialSparsityGap_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < initialSparsityGap u := by
  have hd (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivAt initialSparsityGap (oddsGap t/2) t := by
    have hq : (1-t)/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hL : Real.log (1-(1-t)/2)-Real.log ((1-t)/2) = oddsDifference t := by
      rw [show 1-(1-t)/2 = (1+t)/2 by ring,
        Real.log_div (by linarith [ht.1] : (1+t : ℝ) ≠ 0) (by norm_num),
        Real.log_div (by linarith [ht.2] : (1-t : ℝ) ≠ 0) (by norm_num)]
      unfold oddsDifference
      ring
    have hE := (binaryEntropy_hasDerivAt hq).comp t (((hasDerivAt_id t).const_sub (1 : ℝ)).div_const 2)
    rw [hL] at hE
    have h := (((hasDerivAt_id t).mul (oddsDifference_hasDerivAt ht)).div_const 4).sub
      (hE.const_sub (Real.log 2))
    convert h using 1
    · rfl
    · simp only [oddsGap, id_eq, one_mul]
      have hden : (1-t^2) ≠ 0 := by
        nlinarith [mul_pos (by linarith [ht.1] : 0 < 1+t) (sub_pos.mpr ht.2)]
      field_simp
      <;> ring
  have hmono : StrictMonoOn initialSparsityGap (Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hd x ⟨hx.1.le,hx.2⟩).deriv]
    exact div_pos (oddsGap_pos hx) (by norm_num)
  have hz : initialSparsityGap 0 = 0 := by
    simp [initialSparsityGap,binaryEntropy_eq_binEntropy,one_div]
  rw [← hz]
  exact hmono ⟨le_rfl,zero_lt_one⟩ ⟨hu.1.le,hu.2⟩ hu.1

/-- At balanced pools, the deletion slope at zero tilt strictly exceeds
the information objective at zero sparsity. -/
theorem rowInformation_lt_initial_deletion_slope {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    rowInformation p (Real.log 2) <
      (Real.log 2/2)*(1-2*p)*Real.log ((1-p)/p) := by
  let u := 1-2*p
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith [hp.2],by dsimp [u]; linarith [hp.1]⟩
  have h := initialSparsityGap_pos hu
  have hup : (1-u)/2 = p := by dsimp [u]; ring
  have hl : oddsDifference u = Real.log ((1-p)/p) := by
    have hpu : 0 < 1-p := by linarith [hp.2]
    unfold oddsDifference
    rw [show 1+u = 2*(1-p) by dsimp [u]; ring,show 1-u = 2*p by dsimp [u]; ring,
      Real.log_mul (by norm_num) hpu.ne',Real.log_mul (by norm_num) hp.1.ne',
      Real.log_div hpu.ne' hp.1.ne']
    ring
  have hlog : 0 < Real.log ((1-p)/p) :=
    Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
  have hlog₂ : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh := mul_lt_mul_of_pos_right hlog₂ (mul_pos hu.1 hlog)
  rw [rowInformation_at_balanced]
  unfold initialSparsityGap at h
  rw [hup,hl] at h
  change Real.log 2-binaryEntropy p < (Real.log 2/2)*u*Real.log ((1-p)/p)
  nlinarith only [h,hh]

open Lean in
run_cmd do
  for decl in #[``binaryEntropy, ``rowInformation, ``clip, ``rowInformation_hasDerivAt,
      ``rowInformation_contDiffAt, ``rowInformation_le_clip, ``rowInformation_deriv2,
      ``rowInformation_at_balanced, ``rowInformation_strictAnti, ``rowInformation_positive,
      ``rowInformation_lt_initial_deletion_slope,
      ``rowInformation_deriv2_neg, ``rowInformation_concave] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
