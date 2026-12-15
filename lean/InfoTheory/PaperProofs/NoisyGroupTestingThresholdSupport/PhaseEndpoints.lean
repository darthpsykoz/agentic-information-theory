import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.OptimizedDeletionDerivatives
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Opposite signs of the phase comparisons at small and large sparsity. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem rowDeletion_ge_tilt {θ p x s : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    x*logMoment p s (Real.exp (-x))/(θ+s*(1-θ)) ≤ rowDeletion θ p x := by
  obtain ⟨S,_,hS⟩ := rowDeletion_unique_smooth_tilt hθ.1 hθ.2 hp.1 hp.2
  obtain ⟨_,_,hv,hmax⟩ := hS x hx
  rw [mul_div_assoc,hv]
  by_cases h : s = S x
  · rw [h]
    rfl
  · exact (hmax s hs h).le

set_option maxHeartbeats 700000 in
private theorem initialDeletionSlope {p : ℝ} :
    HasDerivAt (fun s => Real.log 2*logMoment p s (1/2))
      ((Real.log 2/2)*(1-2*p)*logLikelihoodStep p) 0 := by
  have hzero : tiltGain p 0 = 0 := by simp [tiltGain]
  let a := fun s : ℝ => 1-(1/2)*tiltGain p s
  have ha : HasDerivAt a (-(1/2*(logLikelihoodStep p*(upMass p 0-downMass p 0)))) 0 :=
    ((tiltGain_hasDeriv p 0).const_mul (1/2 : ℝ)).const_sub 1
  have a0 : a 0 = 1 := by simp [a,hzero]
  have hlog : HasDerivAt (-Real.log) (-(a 0)⁻¹) (a 0) :=
    (Real.hasDerivAt_log (show a 0 ≠ 0 by rw [a0]; norm_num)).neg
  have h := (hlog.comp 0 ha).const_mul (Real.log 2)
  convert h using 1
  · funext s
    rfl
  · simp [a0,upMass,downMass]
    ring

/-- At an interior sufficiently small exponent, information is the active
constraint at balanced pools. -/
theorem rowDeletion_initial_sparsity_sign {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      rowInformation p (Real.log 2)/(1-θ) < rowDeletion θ p (Real.log 2) := by
  let l := Real.log 2
  let H := fun s => l*logMoment p s (1/2)
  let I := rowInformation p l
  have hl : 0 < l := Real.log_pos (by norm_num)
  have he := rowInformation_lt_initial_deletion_slope hp
  have hslope : HasDerivAt H ((l/2)*(1-2*p)*logLikelihoodStep p) 0 := initialDeletionSlope
  have h0 : H 0 = 0 := by
    have hzero : tiltGain p 0 = 0 := by simp [tiltGain]
    simp [H,logMoment,hzero]
  have hnz : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  have hS : Tendsto (fun s : ℝ => H s/s) (𝓝[>] (0 : ℝ))
      (𝓝 ((l/2)*(1-2*p)*logLikelihoodStep p)) := by
    simpa only [zero_add,sub_zero,h0,slope,div_eq_inv_mul,vsub_eq_sub,smul_eq_mul] using hslope.tendsto_slope_zero_right
  have hhalf : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hsv : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hJ,hsh,hs₀⟩ := ((hS.eventually_const_lt he).and (hhalf.and hsv)).exists
  have hH : Tendsto (fun θ : ℝ => H s/(θ+s*(1-θ)) - I/(1-θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (H s/s-I)) := by
    have hc : ContinuousAt (fun θ : ℝ => H s/(θ+s*(1-θ)) - I/(1-θ)) 0 := by
      apply ContinuousAt.sub
      · have hb : ContinuousAt (fun θ : ℝ => θ+s*(1-θ)) 0 := by fun_prop
        have hne : (fun θ : ℝ => θ+s*(1-θ)) 0 ≠ 0 := by
          change (0 : ℝ)+s*(1-0) ≠ 0
          simpa using hs₀.ne'
        exact continuousAt_const.div hb hne
      · have hb : ContinuousAt (fun θ : ℝ => 1-θ) 0 := by fun_prop
        have hne : (fun θ : ℝ => 1-θ) 0 ≠ 0 := by
          change (1 : ℝ)-0 ≠ 0
          norm_num
        exact continuousAt_const.div hb hne
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    change Tendsto _ _ (𝓝 (H s/((0 : ℝ)+s*(1-0))-I/(1-0))) at hlim
    simpa only [zero_add,sub_zero,mul_one,div_one] using hlim
  have ht : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨θ,hθJ,hθ₁,hθ₀⟩ := ((hH.eventually_const_lt (sub_pos.mpr hJ)).and (ht.and hsv)).exists
  have hq : Real.exp (-l) = 1/2 := by dsimp [l]; rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  have hb := rowDeletion_ge_tilt ⟨hθ₀,hθ₁⟩ hp hl ⟨hs₀.le,hsh.le⟩
  rw [hq] at hb
  exact ⟨θ,⟨hθ₀,hθ₁⟩,(sub_pos.mp hθJ).trans_le hb⟩

/-- At an interior sufficiently large exponent, deletion is the active
constraint uniformly over the permitted normalized pool sizes. -/
theorem rowDeletion_terminal_sparsity_sign {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (Real.log 2) 1,
      rowDeletion θ p x < rowInformation p x/(1-θ) := by
  let G := -Real.log (1-tiltGain p (1/2))
  let I := rowInformation p 1
  have hG₀ : 0 ≤ G := by
    have ha := tiltGain_mem_Ico hp (show (1/2 : ℝ) ∈ Icc 0 (1/2) by norm_num)
    exact neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr ha.2).le (by linarith [ha.1]))
  have hI : 0 < I := rowInformation_positive hp
    ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))
  let d := min (1/2) (I/(2*G+1))
  have hd : 0 < d := lt_min (by norm_num) (div_pos hI (by linarith))
  have hd' : d ≤ 1/2 := min_le_left _ _
  let θ := 1-d
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith,by dsimp [θ]; linarith⟩
  have hθ' : (1/2 : ℝ) ≤ θ := by dsimp [θ]; linarith
  have hratio : 2*G < I/(1-θ) := by
    have hh := (le_div_iff₀ (show 0 < 2*G+1 by linarith)).mp (min_le_right (1/2 : ℝ) (I/(2*G+1)))
    have he : 1-θ = d := by dsimp [θ]; ring
    rw [he]
    apply (lt_div_iff₀ hd).mpr
    nlinarith only [hh,hd]
  refine ⟨θ,hθ,?_⟩
  intro x hx
  have hx₀ : 0 < x := (Real.log_pos (by norm_num)).trans_le hx.1
  have hq : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx₀.le)
  have htilt := tiltGain_mem_Ico hp (show (1/2 : ℝ) ∈ Icc 0 (1/2) by norm_num)
  have hF : rowDeletion θ p x ≤ 2*G := by
    unfold rowDeletion
    refine csSup_le ⟨_,⟨0,⟨le_rfl,by norm_num⟩,rfl⟩⟩ ?_
    rintro _ ⟨s,hs,rfl⟩
    have ha := tiltGain_mem_Ico hp hs
    have ham := (tiltGain_strictMono hp).monotoneOn hs
      (show (1/2 : ℝ) ∈ Icc 0 (1/2) by norm_num) hs.2
    have hprod := (mul_le_of_le_one_left ha.1 hq).trans ham
    have hpos := sub_pos.mpr htilt.2
    have hlog : logMoment p s (Real.exp (-x)) ≤ G :=
      neg_le_neg (Real.log_le_log hpos (sub_le_sub_left hprod _))
    have hden : θ ≤ θ+s*(1-θ) := le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.mpr hθ.2.le))
    have hD : 0 < θ+s*(1-θ) := hθ.1.trans_le hden
    apply (div_le_iff₀ hD).mpr
    have hL : x*logMoment p s (Real.exp (-x)) ≤ G :=
      (mul_le_mul_of_nonneg_left hlog hx₀.le).trans (mul_le_of_le_one_left hG₀ hx.2)
    have h1 := mul_le_mul_of_nonneg_left (hθ'.trans hden) (show 0 ≤ 2*G by positivity)
    nlinarith only [hL,h1]
  have hi : I ≤ rowInformation p x := (rowInformation_strictAnti hp).antitoneOn
    (mem_Ici.mpr hx.1) (mem_Ici.mpr (hx.1.trans hx.2)) hx.2
  exact hF.trans_lt (hratio.trans_le (div_le_div_of_nonneg_right hi (sub_nonneg.mpr hθ.2.le)))

open Lean in
run_cmd do
  for decl in #[``rowDeletion_initial_sparsity_sign, ``rowDeletion_terminal_sparsity_sign] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
