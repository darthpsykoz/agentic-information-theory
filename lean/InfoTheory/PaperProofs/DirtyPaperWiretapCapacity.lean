import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Binning
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCovering
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CoveringExponent
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCovering
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Benchmark
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Comparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InfiniteState
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Optimizer
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ZeroCapacity

/-! Scalar optimization and finite-block degradation for the Gaussian dirty-paper wiretap channel. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem benchmark_minCorrelation {v : ℝ} (hv : 0 ≤ v) :
    minCorrelation 1 1 v = v/2 := by
  simp [minCorrelation, max_eq_left hv]

private theorem benchmark_tradeoff_lt {v : ℝ} (hv : v ∈ Icc 0 4) :
    tradeoff 2 (v, minCorrelation 1 1 v) < 1 := by
  have hv0 : 0 ≤ v := hv.1
  have hv2 : 0 ≤ v+2 := by positivity
  have hsq : (v/2 * Real.sqrt (v+2))^2 < (v+1)^2 := by
    rw [mul_pow, Real.sq_sqrt hv2]
    have hk := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv.1 hv2) (sub_nonpos.mpr hv.2)
    nlinarith only [hk]
  have hbound := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  unfold tradeoff
  rw [benchmark_minCorrelation hv.1]
  linarith

private theorem benchmark_phi_low {v : ℝ} (hv : v ∈ Icc 0 2) :
    phi 1 2 (v, minCorrelation 1 1 v) = wiretapRate 1 2 v := by
  have hw : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 0 := by
    have hs : Real.sqrt (v+2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hv.2]⟩
    unfold tradeoff
    rw [benchmark_minCorrelation hv.1]
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hs)]
  have hb : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 1 := hw.trans (by norm_num)
  simp [phi, hb, penalty, max_eq_right hw, wiretapRate, gaussianRate]

/-- The scalar objective under the exact substitution in the benchmark theorem. -/
theorem benchmark_phi_substitution {x : ℝ} (hx : x ∈ Icc 0 (Real.sqrt 6-2)) :
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 = benchmarkBits x := by
  let v := benchmarkV x
  let z := benchmarkZ x
  let g := 2-2*x-x^2
  have h0 : 0 ≤ x := hx.1
  have hhalf : x ≤ 1/2 := hx.2.trans (by
    have h : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith)
  have h2 : 0 ≤ x+2 := by positivity
  have hv2 : 0 ≤ v := by dsimp [v,benchmarkV]; positivity
  have hv4 : v ≤ 4 := by
    have hs := pow_le_pow_left₀ h2 (by linarith [hx.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    dsimp [v,benchmarkV]
    nlinarith only [hs]
  have hsqrt : Real.sqrt (v+2) = x+2 := by
    rw [show v+2 = (x+2)^2 by dsimp [v,benchmarkV]; ring, Real.sqrt_sq_eq_abs, abs_of_nonneg h2]
  let p : ℝ × ℝ := (v, minCorrelation 1 1 v)
  have hw : tradeoff 2 p = z/2 := by
    dsimp [p,tradeoff]
    rw [benchmark_minCorrelation hv2, hsqrt]
    dsimp [z,benchmarkZ]
    ring
  have hz₀ : 0 ≤ z := mul_nonneg hv2 h0
  have Hlt : tradeoff 2 p < 1 := benchmark_tradeoff_lt ⟨hv2,hv4⟩
  have hz₂ : z < 2 := by linarith
  have hden : 0 < 8-4*z := by linarith
  have h4z : 0 < 4-z := by linarith
  let d := z^2/(8-4*z)
  have hd₀ : 0 ≤ d := div_nonneg (sq_nonneg _) hden.le
  have hpen : penalty 2 p = d := by
    unfold penalty
    rw [hw, max_eq_left (by positivity)]
    dsimp [d]
    rw [show 8-4*z = 4*(2-2*(z/2)) by ring, ← div_div]
    congr 1
    ring
  have hQ : 0 < 8-4*z+z^2 := benchmarkQ_pos x
  have heV : (1+v/1)/(1+v/2) = 2*(1+v)/(2+v) := by
    field_simp [show 0 < 2+v by positivity]
  have heD : (1+d/1)/(1+d/2) = 2*(8-4*z+z^2)/(4-z)^2 := by
    have h2den : 0 < (8-4*z)*2 := by positivity
    have hn : 1+d/1 = (8-4*z+z^2)/(8-4*z) := by
      rw [div_one, (eq_div_iff hden.ne')]
      dsimp [d]
      rw [add_mul, div_mul_cancel₀ _ hden.ne']
      ring
    have hd : 1+d/2 = (4-z)^2/((8-4*z)*2) := by
      apply (eq_div_iff h2den.ne').mpr
      dsimp [d]
      rw [div_div, add_mul, div_mul_cancel₀ _ h2den.ne']
      ring
    rw [hn, hd, div_div_div_comm]
    have hc : (8-4*z)/((8-4*z)*2) = (1/2 : ℝ) := by
      rw [← div_div, div_self hden.ne']
    rw [hc]
    field_simp [h4z.ne']
  have hR : ((1+v/1)/(1+v/2))/((1+d/1)/(1+d/2)) = benchmarkRatio x := by
    rw [heV,heD]
    have eV : 2+v = (x+2)^2 := by dsimp [v,benchmarkV]; ring
    have eZ : 4-z = (x+2)*g := by dsimp [z,g,benchmarkZ,benchmarkV,v]; ring
    unfold benchmarkRatio benchmarkP benchmarkQ
    change _ = (1+v)*g^2/(8-4*z+z^2)
    rw [eV,eZ]
    field_simp [hQ.ne',show 0 < x+2 by positivity]
  change phi 1 2 p / Real.log 2 = _
  unfold phi
  rw [ite_eq_left Hlt.le, hpen, wiretapRate_log (by norm_num) (by norm_num) hv2,
    wiretapRate_log (by norm_num) (by norm_num) hd₀, ← sub_div,
    ← Real.log_div (by positivity) (by positivity), hR, benchmarkBits]
  ring

/-- The scalar maximization in Theorem 3, with the exact reported decimal bracket. -/
theorem benchmark_scalar_max {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    benchmarkV x ∈ momentInterval 1 1 ∧
    IsMaxOn (fun v => phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2)
      (momentInterval 1 1) (benchmarkV x) ∧
    (3157933583 / 10^10 : ℝ) <
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 ∧
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 <
      3157933584 / 10^10 := by
  obtain ⟨hx', hm⟩ := benchmark_ratio_unique_max hx hf
  have hI : momentInterval 1 1 = Icc 0 4 := by norm_num [momentInterval]
  have hhalf : Real.sqrt 6-2 ≤ (1/2 : ℝ) := by
    have hs : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hV : benchmarkV x ∈ Icc 0 4 := by
    have hs := pow_le_pow_left₀ (by linarith [hx'.1] : 0 ≤ x+2)
      (by linarith [hx'.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    unfold benchmarkV
    exact ⟨by positivity [hx'.1],by nlinarith only [hs]⟩
  have hbits (y : ℝ) (hy : y ∈ Icc 0 (Real.sqrt 6-2)) : benchmarkBits y ≤ benchmarkBits x := by
    by_cases h : y = x
    · simp [h]
    unfold benchmarkBits
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (benchmarkRatio_pos ⟨hy.1,hy.2.trans hhalf⟩) (hm y hy h).le)
      (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  refine ⟨hI ▸ hV, ?_, ?_⟩
  · intro v hv
    rw [hI] at hv
    change phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2 ≤
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2
    rw [benchmark_phi_substitution hx']
    by_cases hv' : v ≤ 2
    · have h2 : (2 : ℝ) ∈ Icc 0 2 := by norm_num [mem_Icc]
      have hzero : (0 : ℝ) ∈ Icc 0 (Real.sqrt 6-2) := ⟨le_rfl,hx'.1.trans hx'.2⟩
      have he : benchmarkBits 0 = wiretapRate 1 2 2 / Real.log 2 := by
        rw [← benchmark_phi_substitution hzero]
        norm_num [benchmarkV, benchmark_phi_low h2]
      rw [benchmark_phi_low ⟨hv.1,hv'⟩]
      exact (div_le_div_of_nonneg_right (wiretapRate_mono (by norm_num) (by norm_num) hv.1 hv')
        (Real.log_nonneg (by norm_num))).trans (he ▸ hbits 0 hzero)
    · let y := Real.sqrt (v+2)-2
      have hy : y ∈ Icc 0 (Real.sqrt 6-2) := ⟨by
        have hs : (2 : ℝ) ≤ Real.sqrt (v+2) :=
          (Real.le_sqrt (by norm_num) (by linarith [hv.1])).mpr (by linarith)
        dsimp [y]
        linarith, by dsimp [y]; linarith [Real.sqrt_le_sqrt (show v+2 ≤ 6 by linarith [hv.2])]⟩
      have hy' : benchmarkV y = v := by
        dsimp [benchmarkV,y]
        nlinarith only [Real.sq_sqrt (show 0 ≤ v+2 by linarith [hv.1])]
      rw [← hy', benchmark_phi_substitution hy]
      exact hbits y hy
  · rw [benchmark_phi_substitution hx']
    exact benchmark_bits_bracket hx hf

run_cmd do
  for result in #[``noisyMessageLaw_semigroup, ``noisyMessageLaw_eq_map,
      ``blockMutualInformation_noisy_le, ``blockMutualInformation_ne_top,
      ``messageInformation_le_of_noise_order, ``normalized_messageInformation_difference_nonpos,
      ``normalized_outputInformation_difference_nonpos, ``messageInformation_eq_zero_of_zero_power,
      ``feasible_iff, ``minCorrelation_feasible, ``residual_nonneg,
      ``denominator_pos, ``phi_branches_eq, ``continuousOn_phi, ``antitone_phi,
      ``exists_phi_maximizer, ``tradeoff_pos_of_maximizer,
      ``scalarValue_tendsto_infiniteState, ``scalarValue_tendsto_noiseless, ``gaussianRate_mono,
      ``wiretapRate_log, ``wiretapRate_mono, ``continuousOn_gaussianRate, ``mmse_comparison, ``interior_endpoint_comparison,
      ``benchmarkRatio_deriv, ``benchmark_unique_root, ``benchmark_ratio_unique_max,
      ``benchmark_bits_bracket, ``benchmark_phi_substitution, ``benchmark_scalar_max,
      ``blockEquivocation_nonneg_of_uniform, ``blockEquivocation_le_fano,
      ``blockInformationBits_ge_fano_of_uniform, ``blockError_le_one,
      ``blockEquivocation_eq_informationGap, ``normalized_blockInformationBits_gap_le,
      ``normalized_blockEquivocation_le, ``rate_le_blockLeakage_add_fano,
      ``GaussianWiretapBlockCode.informationGap_nonpos, ``GaussianWiretapBlockCode.messageCount_ge_iff,
      ``GaussianWiretapBlockCode.equivocation_le, ``GaussianWiretapBlockCode.weakRate_le,
      ``weakRate_le_of_informationGap, ``equivocationRate_le_of_informationGap,
      ``weakRate_nonpos_of_zeroCapacity, ``equivocationRate_nonpos_of_zeroCapacity,
      ``GaussianWiretapBlockCode.zeroRateCode_exact, ``zero_secrecy_capacities,
      ``scale_noise, ``block_moments,
      ``truncated_ratio_bound, ``soft_covering_bound,
      ``iid_soft_covering,
      ``gaussianIota_pdf, ``gaussian_soft_covering,
      ``benchmark_root_bracket, ``benchmark_parameters,
      ``comparison_denominator, ``comparison_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
