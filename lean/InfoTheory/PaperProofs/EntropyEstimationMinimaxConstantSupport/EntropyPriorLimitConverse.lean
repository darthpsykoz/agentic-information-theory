import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyPriorFiniteConverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyConverseRates

/-! Passing the exact finite entropy converse to the asymptotic prior separation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The deterministic centers differ only in the expected entropy of the random coordinates. -/
theorem entropyNormalizedPriorCenter_gap (d : ℕ) (w : ℝ≥0) (M meanP meanQ : ℝ) :
    |entropyNormalizedPriorCenter d w M meanP - entropyNormalizedPriorCenter d w M meanQ| =
      (d : ℝ)/((d+1 : ℕ) : ℝ) * |meanP-meanQ| := by
  unfold entropyNormalizedPriorCenter
  have he : M/(d+1 : ℕ)*Real.log M - ((w : ℝ)*Real.log w+(d : ℝ)*meanP)/(d+1 : ℕ) -
      (M/(d+1 : ℕ)*Real.log M - ((w : ℝ)*Real.log w+(d : ℝ)*meanQ)/(d+1 : ℕ)) =
      ((d : ℝ)/((d+1 : ℕ) : ℝ))*(meanQ-meanP) := by ring
  rw [he, abs_mul, abs_sub_comm meanQ meanP, abs_of_nonneg (by positivity)]

/-- The actual two-prior lower bound along an alphabet trajectory, given the
proved mixed-count TV limit and the deterministic positivity and size of the reserve. -/
theorem entropyPriorLimitConverse_root_lower {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (L w : ι → ℝ≥0) (M : ι → ℝ) (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 μ) (hν : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 ν)
    (hμf : MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 μ)
    (hνf : MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 ν)
    {c cM : ℝ} (hc : 0 < c) (hcM : 0 < cM)
    (hL : ∀ᶠ i in l, 1 ≤ (L i : ℝ))
    (hL' : ∀ᶠ i in l, (L i : ℝ) = Real.log (d i+1 : ℕ))
    (hdn : ∀ᶠ i in l, c*(d i : ℝ) ≤ (n i : ℝ)*(L i : ℝ))
    (hMlow : ∀ᶠ i in l, cM*((d i+1 : ℕ) : ℝ) ≤ M i)
    (hwP : ∀ᶠ i in l, 0 < w i)
    (hwlog : ∀ᶠ i in l, |Real.log (w i : ℝ)| ≤ 4*Real.log (d i+1 : ℕ))
    (hclock : ∀ᶠ i in l, M i = ((n i : ℝ)+(n i : ℝ)^(3/4 : ℝ))*(L i : ℝ))
    (hcenterp : ∀ᶠ i in l, (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂μ) = M i)
    (hcenterq : ∀ᶠ i in l, (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂ν) = M i)
    (htv : Tendsto (fun i => discreteMassTV (entropyPriorMixedCountMass (d := d i) (L i) (w i) μ)
      (entropyPriorMixedCountMass (L i) (w i) ν)) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, |(∫ y : ℝ≥0, (y : ℝ)*Real.log y ∂μ)-(∫ y : ℝ≥0, (y : ℝ)*Real.log y ∂ν)|/2 - δ ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/((d i+1 : ℕ) : ℝ) *
        Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1)) := by
  let S (i : ι) := ((d i+1 : ℕ) : ℝ)
  let g (i : ι) := (n i : ℝ)^(3/4 : ℝ)
  let b (i : ι) := (S i)^(3/4 : ℝ)
  let f (y : ℝ≥0) := (y : ℝ)*Real.log y
  let aP := ∫ y, f y ∂μ
  let aQ := ∫ y, f y ∂ν
  let A := max |aP| |aQ|
  let e (i : ι) := b i/S i*(2+|Real.log (w i : ℝ)|+2*(d i : ℝ)*A/M i)+2*b i/S i
  let V := variance (fun y : ℝ≥0 => (y : ℝ)) μ + variance (fun y : ℝ≥0 => (y : ℝ)) ν
  let Vf := variance f μ + variance f ν
  let sp (i : ι) := (d i : ℝ)*V/((L i : ℝ)*(g i/2))^2 + 2*(1/(g i/2)+(n i : ℝ)/(g i/2)^2)
  let ep (i : ι) := (d i : ℝ)*V/(b i)^2 + (d i : ℝ)*Vf/(b i)^2
  let tv (i : ι) := discreteMassTV (entropyPriorMixedCountMass (d := d i) (L i) (w i) μ)
    (entropyPriorMixedCountMass (L i) (w i) ν)
  let gap := |aP-aQ|
  have hV : 0 ≤ V := add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have hVf : 0 ≤ Vf := add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have he : Tendsto e l (𝓝 0) := entropyConverse_normalization_error_tendsto d hd M
    (fun i => (w i : ℝ)) hcM (le_trans (abs_nonneg aP) (le_max_left ..)) hMlow hwlog
  have hsp : Tendsto sp l (𝓝 0) := entropyConverse_shortage_error_tendsto n d hn
    (fun i => (L i : ℝ)) hc hV hL hdn
  have hep : Tendsto ep l (𝓝 0) := entropyConverse_empirical_error_tendsto d hd V Vf hV hVf
  have hS : Tendsto S l atTop := by
    have hd' : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
    simpa only [S, Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right l 1 hd'
  have hbdiv (i : ι) : b i/S i = (S i)^(-(1/4 : ℝ)) := by
    have hs : 0 < S i := by unfold S; positivity
    unfold b
    calc
      _ = (S i)^(3/4 : ℝ)/(S i)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hs]; norm_num
  have hb : ∀ᶠ i in l, b i ≤ M i/2 := by
    have hlim : Tendsto (fun i => b i/S i) l (𝓝 0) := by
      simp_rw [hbdiv]
      exact (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hS
    filter_upwards [hMlow, hlim.eventually (gt_mem_nhds (show 0 < cM/2 by positivity))] with i hi hj
    have hs : 0 < S i := by unfold S; positivity
    have hbi := (div_lt_iff₀ hs).mp hj
    linarith only [hi,hbi]
  have hfraction : Tendsto (fun i => (d i : ℝ)/S i) l (𝓝 1) := by
    have hi := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hS
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at h
    apply h.congr
    intro i
    have hs : 0 < S i := by unfold S; positivity
    field_simp [hs.ne']
    unfold S
    push_cast
    ring
  let midpoint (i : ι) := (d i : ℝ)/S i*gap
  have hmid : Tendsto midpoint l (𝓝 gap) := by simpa only [one_mul] using hfraction.mul_const gap
  let fact (i : ι) := (n i : ℝ)/((n i : ℝ)+g i)
  have hfact : Tendsto fact l (𝓝 1) := by
    have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
    have ht := (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hn'
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add ht).inv₀ (by norm_num : (1 : ℝ)+0 ≠ 0)
    rw [add_zero, inv_one] at h
    apply h.congr'
    filter_upwards [hn'.eventually_gt_atTop 0] with i hi
    let N := (n i : ℝ)
    have hN : 0 < N := hi
    have hg' : g i/N = N^(-(1/4 : ℝ)) := by
      change N^(3/4 : ℝ)/N = _
      calc
        _ = N^(3/4 : ℝ)/N^(1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hN]; norm_num
    change (1+N^(-(1/4 : ℝ)))⁻¹ = N/(N+g i)
    rw [← hg', ← div_self hN.ne', ← add_div, inv_div]
  let lower (i : ι) := (max 0 (midpoint i-2*e i))^2/4*(1-tv i-sp i-ep i)*(fact i)^2
  have hlim : Tendsto lower l (𝓝 (gap^2/4)) := by
    have hgap0 : 0 ≤ gap := abs_nonneg _
    have hA := ((tendsto_const_nhds (x := (0 : ℝ))).max (hmid.sub (he.const_mul 2))).pow 2 |>.div_const 4
    have hB := (((tendsto_const_nhds (x := (1 : ℝ))).sub htv).sub hsp).sub hep
    have h := (hA.mul hB).mul (hfact.pow 2)
    simpa only [lower, mul_zero, sub_zero, max_eq_right hgap0, one_pow, mul_one] using h
  let r (i : ι) := entropyFixedSizeMinimaxRisk (n i) (d i+1)
  let R (i : ι) := (n i : ℝ)*(L i : ℝ)/S i * Real.sqrt (r i)
  have hR0 (i : ι) : 0 ≤ R i := by unfold R; positivity
  have hfin : ∀ᶠ i in l, lower i ≤ (R i)^2 := by
    filter_upwards [hL,hMlow,hwP,hclock,hcenterp,hcenterq,hb,hn.eventually_gt_atTop 0] with
      i hLi hMi hwi hci hpi hqi hbi hni
    have hL0 : 0 < L i := zero_lt_one.trans_le hLi
    have hs : 0 < S i := by unfold S; positivity
    have hm : 0 < M i := (mul_pos hcM hs).trans_le hMi
    have hg0 : 0 < g i := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hni) _
    have hb0 : 0 < b i := Real.rpow_pos_of_pos hs _
    have hh := entropyNormalizedPrior_minimax_sq_with_moments (n := n i) hL0 hwi μ ν hμ hν hμf hνf
      hg0 hm hb0 hb0 hbi hci hpi hqi
    dsimp only at hh
    have hcenter := entropyNormalizedPriorCenter_gap (d i) (w i) (M i) aP aQ
    change |entropyNormalizedPriorCenter (d i) (w i) (M i) aP -
      entropyNormalizedPriorCenter (d i) (w i) (M i) aQ| = midpoint i at hcenter
    rw [hcenter] at hh
    have heq : (M i/S i)^2 * entropyFixedSizeMinimaxRisk (n i) (d i+1) * (fact i)^2 = (R i)^2 := by
      unfold R fact
      rw [mul_pow, Real.sq_sqrt (entropyFixedSizeMinimaxRisk_nonneg (Nat.succ_pos (d i))), hci]
      have hng : 0 < (n i : ℝ)+g i := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hg0
      field_simp [hs.ne', hng.ne']
      ring
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (fact i))).trans_eq heq
  change ∀ᶠ i in l, gap/2-δ ≤ _
  by_cases hgoal : gap/2-δ ≤ 0
  · filter_upwards [hL'] with i hi
    rw [← hi]
    exact hgoal.trans (hR0 i)
  · have hpos : 0 < gap/2-δ := lt_of_not_ge hgoal
    have hlt : (gap/2-δ)^2 < gap^2/4 := by
      have hs := pow_lt_pow_left₀ (by linarith : gap/2-δ < gap/2) hpos.le two_ne_zero
      convert hs using 1 <;> ring
    filter_upwards [hfin,hL', hlim.eventually (lt_mem_nhds hlt)] with i hi hi' hlow
    rw [← hi']
    exact le_of_pow_le_pow_left₀ two_ne_zero (hR0 i) (hlow.le.trans hi)

run_cmd do
  for declaration in #[``entropyNormalizedPriorCenter_gap, ``entropyPriorLimitConverse_root_lower] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
