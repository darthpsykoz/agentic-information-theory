import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionCurvatureBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Differentiation along the exact maximizing tilt. -/

open Set Filter
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private noncomputable def gainSlope (p s : ℝ) : ℝ :=
  logLikelihoodStep p*(upMass p s-downMass p s)

private noncomputable def gainCurvature (p s : ℝ) : ℝ :=
  -(logLikelihoodStep p)^2*(1-tiltGain p s)

private theorem gainSlope_hasDerivAt (p s : ℝ) :
    HasDerivAt (gainSlope p) (gainCurvature p s) s := by
  let l := logLikelihoodStep p
  have hu := (((hasDerivAt_id s).neg.mul_const l).exp).const_mul (1-p)
  have hd := (((hasDerivAt_id s).mul_const l).exp).const_mul p
  convert (hu.sub hd).const_mul l using 1
  · rfl
  · simp only [gainCurvature, tiltGain, l, id_eq, Pi.neg_apply]
    ring

private noncomputable def alongV (p : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  tiltGain p (S x)*Real.exp (-x)
private noncomputable def alongR (p : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  alongV p S x/(1-alongV p S x)
private noncomputable def alongG (p : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.log (1-alongV p S x)
private noncomputable def alongA (p : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  gainSlope p (S x)/tiltGain p (S x)
private def alongB (θ : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  θ+(S x)*(1-θ)

private theorem alongV_mem {p x : ℝ} {S : ℝ → ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) (hS : S x ∈ Ioo (0 : ℝ) (1/2)) :
    alongV p S x ∈ Ioo (0 : ℝ) 1 := by
  have ha := tiltGain_mem_Ioo hp hS
  exact ⟨mul_pos ha.1 (Real.exp_pos _),
    (mul_le_of_le_one_right ha.1.le (Real.exp_le_one_iff.mpr (by linarith))).trans_lt ha.2⟩

private theorem alongB_pos {θ x : ℝ} {S : ℝ → ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hS : S x ∈ Ioo (0 : ℝ) (1/2)) : 0 < alongB θ S x :=
  add_pos_of_pos_of_nonneg hθ.1 (mul_nonneg hS.1.le (sub_nonneg.mpr hθ.2.le))

private def IsDeletionTilt (θ p : ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ x > 0, S x ∈ Ioo (0 : ℝ) (1/2) ∧
    tiltStationarity θ p (Real.exp (-x)) (S x) = 0 ∧
    rowDeletion θ p x = x * normalizedLogMoment θ p (Real.exp (-x)) (S x)

private theorem along_stationary {θ p x : ℝ} {S : ℝ → ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hS : IsDeletionTilt θ p S) (hx : 0 < x) :
    alongB θ S x * alongA p S x * alongR p S x = (1-θ)*alongG p S x := by
  obtain ⟨hs,hstation,_⟩ := hS x hx
  have hga := (tiltGain_mem_Ioo hp hs).1.ne'
  unfold alongA alongR alongV gainSlope alongB alongG
  unfold tiltStationarity logMomentSlope tiltNormalizer logMoment at hstation
  have he : 1-Real.exp (-x)*tiltGain p (S x) = 1-tiltGain p (S x)*Real.exp (-x) := by ring
  rw [he] at hstation
  have hnorm : 1-tiltGain p (S x)*Real.exp (-x) ≠ 0 := (sub_pos.mpr (alongV_mem hp hx hs).2).ne'
  have hh := sub_eq_zero.mp hstation
  convert hh using 1
  · field_simp [hga,hnorm]
  · rfl

private theorem along_value {θ p x : ℝ} {S : ℝ → ℝ}
    (hS : IsDeletionTilt θ p S) (hx : 0 < x) :
    rowDeletion θ p x = x*alongG p S x/alongB θ S x := by
  rw [(hS x hx).2.2]
  unfold alongG alongV alongB normalizedLogMoment logMoment
  rw [mul_div_assoc, mul_comm (Real.exp (-x))]

private theorem alongV_hasDerivAt {p x sx' : ℝ} {S : ℝ → ℝ} (hSd : HasDerivAt S sx' x)
    (ha : tiltGain p (S x) ≠ 0) :
    HasDerivAt (alongV p S) (alongV p S x*(alongA p S x*sx'-1)) x := by
  have h := (((tiltGain_hasDeriv p (S x)).comp x hSd).mul ((hasDerivAt_neg x).exp))
  convert h using 1
  · rfl
  · change tiltGain p (S x)*Real.exp (-x)*(gainSlope p (S x)/tiltGain p (S x)*sx'-1) =
      gainSlope p (S x)*sx'*Real.exp (-x) + tiltGain p (S x)*(Real.exp (-x)*(-1))
    field_simp [ha]
    ring

private theorem alongG_hasDerivAt {p x sx' : ℝ} {S : ℝ → ℝ} (hSd : HasDerivAt S sx' x)
    (ha : tiltGain p (S x) ≠ 0) (hv : alongV p S x < 1) :
    HasDerivAt (alongG p S) (alongR p S x*(alongA p S x*sx'-1)) x := by
  have h := (((alongV_hasDerivAt hSd ha).const_sub (1 : ℝ)).log (sub_pos.mpr hv).ne').neg
  convert h using 1
  · rfl
  · unfold alongR
    ring

private theorem alongR_hasDerivAt {p x sx' : ℝ} {S : ℝ → ℝ} (hSd : HasDerivAt S sx' x)
    (ha : tiltGain p (S x) ≠ 0) (hv : alongV p S x < 1) :
    HasDerivAt (alongR p S)
      (alongR p S x*(1+alongR p S x)*(alongA p S x*sx'-1)) x := by
  have hvd := alongV_hasDerivAt hSd ha
  convert hvd.div (hvd.const_sub (1 : ℝ)) (sub_pos.mpr hv).ne' using 1
  · rfl
  · unfold alongR
    field_simp [(sub_pos.mpr hv).ne']
    ring

private theorem alongA_hasDerivAt {p x sx' : ℝ} {S : ℝ → ℝ} (hSd : HasDerivAt S sx' x)
    (ha : tiltGain p (S x) ≠ 0) :
    HasDerivAt (alongA p S)
      ((gainCurvature p (S x)/tiltGain p (S x)-(alongA p S x)^2)*sx') x := by
  have ha₁ := (tiltGain_hasDeriv p (S x)).comp x hSd
  have ha₂ := (gainSlope_hasDerivAt p (S x)).comp x hSd
  convert ha₂.div ha₁ ha using 1
  · rfl
  · change (gainCurvature p (S x)/tiltGain p (S x) -
        (gainSlope p (S x)/tiltGain p (S x))^2)*sx' =
      (gainCurvature p (S x)*sx'*tiltGain p (S x) -
        gainSlope p (S x)*(gainSlope p (S x)*sx'))/(tiltGain p (S x))^2
    field_simp [ha]

private theorem alongB_hasDerivAt {θ x sx' : ℝ} {S : ℝ → ℝ} (hSd : HasDerivAt S sx' x) :
    HasDerivAt (alongB θ S) ((1-θ)*sx') x := by
  convert (hSd.mul_const (1-θ)).const_add θ using 1
  · rfl
  · ring

private noncomputable def optimizedSlope (θ p : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  (alongG p S x-x*alongR p S x)/alongB θ S x

private theorem optimized_hasDerivAt {θ p x sx' : ℝ} {S : ℝ → ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hS : IsDeletionTilt θ p S)
    (hx : 0 < x) (hSd : HasDerivAt S sx' x) :
    HasDerivAt (rowDeletion θ p) (optimizedSlope θ p S x) x := by
  have hs := (hS x hx).1
  have hB := alongB_pos hθ hs
  have hG := alongG_hasDerivAt hSd (tiltGain_mem_Ioo hp hs).1.ne' (alongV_mem hp hx hs).2
  have hB' := alongB_hasDerivAt (θ := θ) hSd
  have hstat := along_stationary hp hS hx
  have h := ((hasDerivAt_id x).mul hG).div hB' hB.ne'
  have hd : HasDerivAt (fun x => x*alongG p S x/alongB θ S x) (optimizedSlope θ p S x) x := by
    convert h using 1 <;> try rfl
    simp only [one_mul, id_eq, Pi.mul_apply]
    change (alongG p S x-x*alongR p S x)/alongB θ S x =
      ((alongG p S x+x*(alongR p S x*(alongA p S x*sx'-1)))*alongB θ S x -
        (x*alongG p S x)*((1-θ)*sx'))/(alongB θ S x)^2
    field_simp [hB.ne']
    linear_combination -(x*sx')*hstat
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact along_value hS hz)

private theorem optimized_contDiffOn {θ p : ℝ} {S : ℝ → ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hS : IsDeletionTilt θ p S) (hSd : ContDiffOn ℝ 1 S (Ioi 0)) :
    ContDiffOn ℝ 2 (rowDeletion θ p) (Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt (rowDeletion θ p) (optimizedSlope θ p S x) x :=
    optimized_hasDerivAt hθ hp hS hx
      ((hSd.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  apply (contDiffOn_congr fun x hx => (hd x hx).deriv).mpr
  intro x hx
  have hs := (hS x hx).1
  have hSd' := (hSd x hx).contDiffAt (Ioi_mem_nhds hx)
  have hV : ContDiffAt ℝ 1 (alongV p S) x := by
    unfold alongV tiltGain
    fun_prop
  have hf : ContDiffAt ℝ 1 (fun x => 1-alongV p S x) x := contDiffAt_const.sub hV
  have hV₁ : 1-alongV p S x ≠ 0 := (sub_pos.mpr (alongV_mem hp hx hs).2).ne'
  have hR : ContDiffAt ℝ 1 (alongR p S) x := hV.div hf hV₁
  have hG : ContDiffAt ℝ 1 (alongG p S) x := (hf.log hV₁).neg
  have hB : ContDiffAt ℝ 1 (alongB θ S) x := by unfold alongB; fun_prop
  exact ((hG.sub (contDiffAt_id.mul hR)).div hB (alongB_pos hθ hs).ne').contDiffWithinAt

private theorem gainCurvature_lower {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hs : s ∈ Ioo (0 : ℝ) (1/2)) :
    1/(1-tiltGain p s) ≤ -gainCurvature p s/(gainSlope p s)^2 := by
  have ha := tiltGain_mem_Ioo hp hs
  have hA : 0 < gainSlope p s := tiltGain_slope_pos hp hs
  have hU : 0 ≤ upMass p s := mul_nonneg (by linarith [hp.2]) (Real.exp_nonneg _)
  have hD : 0 ≤ downMass p s := mul_nonneg hp.1.le (Real.exp_nonneg _)
  have hsum : upMass p s + downMass p s = 1-tiltGain p s := by
    unfold upMass downMass tiltGain
    ring
  have hsq : (upMass p s-downMass p s)^2 ≤ (upMass p s+downMass p s)^2 := by
    nlinarith [mul_nonneg hU hD]
  apply (div_le_div_iff₀ (sub_pos.mpr ha.2) (sq_pos_of_pos hA)).mpr
  have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (logLikelihoodStep p))
  rw [hsum] at hm
  unfold gainSlope gainCurvature
  nlinarith only [hm]

set_option maxHeartbeats 1200000 in
private theorem optimized_deriv2_neg {θ p x : ℝ} {S : ℝ → ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hS : IsDeletionTilt θ p S) (hSd : ContDiffOn ℝ 1 S (Ioi 0))
    (hx : x ∈ Icc (Real.log 2) 1) : deriv (deriv (rowDeletion θ p)) x < 0 := by
  have hx₀ : 0 < x := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hx.1
  let sx' := deriv S x
  have hpath (y : ℝ) (hy : 0 < y) : HasDerivAt S (deriv S y) y :=
    ((hSd.differentiableOn (by norm_num) y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have hSd' : HasDerivAt S sx' x := hpath x hx₀
  let a := tiltGain p (S x)
  let b := alongB θ S x
  let r := alongR p S x
  let g := alongG p S x
  let A := alongA p S x
  let U := gainCurvature p (S x)/a
  let M := -U/A^2-r
  let N := 1+r-r/g
  let τ := 1-θ
  have hs := (hS x hx₀).1
  have ha : a ∈ Ioo (0 : ℝ) 1 := tiltGain_mem_Ioo hp hs
  have hA₀ : 0 < gainSlope p (S x) := tiltGain_slope_pos hp hs
  have hA : 0 < A := div_pos hA₀ ha.1
  have hb : 0 < b := alongB_pos hθ hs
  have hv := alongV_mem hp hx₀ hs
  have hM : a/(1-a) ≤ M+r := by
    have h := mul_le_mul_of_nonneg_left (gainCurvature_lower hp hs) ha.1.le
    have h₁ : a*(1/(1-a)) = a/(1-a) := by ring
    have h₂ : a*(-gainCurvature p (S x)/(gainSlope p (S x))^2) = M+r := by
      dsimp only [M,U,A,alongA]
      field_simp [ha.1.ne', hA₀.ne', show a ≠ 0 from ha.1.ne']
      ring
    rwa [h₁, h₂] at h
  obtain ⟨hMp,hr,hg,_,_,_,_⟩ := deletionCurvature_factors hx ha hM
  change 0 < M at hMp
  change 0 < r at hr
  change 0 < g at hg
  have hstat : b*A*r = τ*g := along_stationary hp hS hx₀
  have hτ : τ = b*A*r/g := (eq_div_iff hg.ne').mpr hstat.symm
  have hB' : HasDerivAt (alongB θ S) (τ*sx') x := alongB_hasDerivAt hSd'
  have hG' : HasDerivAt (alongG p S) (r*(A*sx'-1)) x := alongG_hasDerivAt hSd' ha.1.ne' hv.2
  have hR' : HasDerivAt (alongR p S) (r*(1+r)*(A*sx'-1)) x :=
    alongR_hasDerivAt hSd' ha.1.ne' hv.2
  have hA' : HasDerivAt (alongA p S) ((U-A^2)*sx') x := alongA_hasDerivAt hSd' ha.1.ne'
  have hstatD :
      τ*sx'*A*r + b*((U-A^2)*sx')*r + b*A*(r*(1+r)*(A*sx'-1)) -
        τ*(r*(A*sx'-1)) = 0 := by
    let f (y : ℝ) := alongB θ S y*alongA p S y*alongR p S y-τ*alongG p S y
    have hd : HasDerivAt f (τ*sx'*A*r+b*((U-A^2)*sx')*r+
        b*A*(r*(1+r)*(A*sx'-1))-τ*(r*(A*sx'-1))) x := by
      convert ((hB'.mul hA').mul hR').sub (hG'.const_mul τ) using 1 <;> try rfl
      change _ = (τ*sx'*A+b*((U-A^2)*sx'))*r+b*A*(r*(1+r)*(A*sx'-1))-τ*(r*(A*sx'-1))
      ring
    have hzero : (fun _ : ℝ => 0) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx₀] with y hy
      exact (sub_eq_zero.mpr (along_stationary hp hS hy)).symm
    simpa using (hd.congr_of_eventuallyEq hzero).deriv.symm
  have hbalance :
      τ*sx'*A*r+b*((U-A^2)*sx')*r+b*A*(r*(1+r)*(A*sx'-1))-τ*(r*(A*sx'-1)) =
        -(b*r*A)*(A*M*sx'+N) := by
    rw [hτ]
    dsimp only [M,N]
    field_simp [hA.ne',hg.ne']
    ring
  have hopt : A*M*sx'+N = 0 := by
    rw [hbalance] at hstatD
    exact (mul_eq_zero.mp hstatD).resolve_left (neg_ne_zero.mpr (mul_pos (mul_pos hb hr) hA).ne')
  have hs' : sx' = -N/(A*M) := by
    apply (eq_div_iff (mul_pos hA hMp).ne').mpr
    linarith only [hopt, show sx'*(A*M) = A*M*sx' by ring]
  have hnum : HasDerivAt (fun y => alongG p S y-y*alongR p S y)
      (r*(A*sx'-1)-r-x*(r*(1+r)*(A*sx'-1))) x := by
    convert hG'.sub ((hasDerivAt_id x).mul hR') using 1 <;> try rfl
    change _ = r*(A*sx'-1)-(1*r+x*(r*(1+r)*(A*sx'-1)))
    ring
  have hF' : HasDerivAt (optimizedSlope θ p S)
      ((r*(-2+x*(1+r))+x*r*N^2/M)/b) x := by
    convert hnum.div hB' hb.ne' using 1 <;> try rfl
    change (r*(-2+x*(1+r))+x*r*N^2/M)/b =
      ((r*(A*sx'-1)-r-x*(r*(1+r)*(A*sx'-1)))*b-(g-x*r)*(τ*sx'))/b^2
    rw [hs', hτ]
    dsimp only [N]
    field_simp [hA.ne',hMp.ne',hg.ne',hb.ne']
    ring
  have hFeq : deriv (rowDeletion θ p) =ᶠ[𝓝 x] optimizedSlope θ p S := by
    filter_upwards [Ioi_mem_nhds hx₀] with y hy
    exact (optimized_hasDerivAt hθ hp hS hy (hpath y hy)).deriv
  rw [(hF'.congr_of_eventuallyEq hFeq).deriv]
  exact div_neg_of_neg_of_pos (deletionCurvature_expression_neg hx ha hM) hb

/-- The optimized deletion objective is twice continuously differentiable and
has strictly negative second derivative on the paper's clipping interval. -/
theorem rowDeletion_concave {θ p : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ContDiffOn ℝ 2 (rowDeletion θ p) (Icc (Real.log 2) 1) ∧
      (∀ x ∈ Icc (Real.log 2) 1, deriv (deriv (rowDeletion θ p)) x < 0) ∧
      StrictConcaveOn ℝ (Icc (Real.log 2) 1) (rowDeletion θ p) := by
  obtain ⟨S,hSd,hS'⟩ := rowDeletion_unique_smooth_tilt hθ.1 hθ.2 hp.1 hp.2
  have hS : IsDeletionTilt θ p S := fun x hx => ⟨(hS' x hx).1,(hS' x hx).2.1,(hS' x hx).2.2.1⟩
  have h : ContDiffOn ℝ 2 (rowDeletion θ p) (Icc (Real.log 2) 1) :=
    (optimized_contDiffOn hθ hp hS hSd).mono (fun _ hx =>
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hx.1)
  have hneg : ∀ x ∈ Icc (Real.log 2) 1, deriv (deriv (rowDeletion θ p)) x < 0 :=
    fun _ hx => optimized_deriv2_neg hθ hp hS hSd hx
  exact ⟨h,hneg,strictConcaveOn_of_deriv2_neg (convex_Icc _ _) h.continuousOn
    (fun x hx => hneg x (interior_subset hx))⟩

open Lean in
run_cmd do
  for decl in #[``optimized_hasDerivAt, ``optimized_contDiffOn, ``optimized_deriv2_neg, ``rowDeletion_concave] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
