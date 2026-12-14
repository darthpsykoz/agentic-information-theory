import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseOperational

/-! The operational limit in Theorem 2 from the deterministic density profile and entropy estimates. -/

open Filter InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private theorem densityProfile_mono_left (t b : ℝ) : Monotone (fun a => densityProfile t a b) := by
  intro a a' h
  dsimp [densityProfile]
  gcongr

private theorem densityProfile_mono_right (t a : ℝ) : Monotone (densityProfile t a) := by
  intro b b' h
  dsimp [densityProfile]
  gcongr

private theorem densityProfile_zero {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    densityProfile t 0 0 = 0 := by
  have h₁ : 0 ≤ t - 1 := by linarith [ht.1]
  have h₂ : t - 2 ≤ 0 := by linarith [ht.2]
  simp [densityProfile, h₁, h₂]

private theorem tendsto_log2_atTop : Tendsto log2 atTop atTop := by
  exact Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))

private theorem log2_pos_of_one_lt {x : ℝ} (h : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos h) (Real.log_pos (by norm_num))

private theorem log2_mono_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

private theorem tendsto_log2_mul_div (C : ℝ) (hC : 0 < C) :
    Tendsto (fun x : ℝ => log2 (C*x)/x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => log2 x / x) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa [log2, div_right_comm] using h.div_const (Real.log 2)
  have hc := tendsto_const_nhds (x := log2 C) |>.div_atTop tendsto_id
  have h := hc.add hlog
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold log2
  rw [Real.log_mul hC.ne' hx.ne']
  dsimp only [id]
  ring

/-- The published bucketing overhead with `K = log₂(20 log₂ M)` is negligible on the entropy scale. -/
theorem tendsto_randomGraph_bucketingOverhead (c : ℝ) :
    Tendsto (fun M : ℕ => bucketingOverhead M (log2 (20 * log2 M)) c / log2 M) atTop (𝓝 0) := by
  let D (M : ℕ) : ℝ := log2 M
  have hD : Tendsto D atTop atTop := tendsto_log2_atTop.comp tendsto_natCast_atTop_atTop
  have hK := (tendsto_log2_mul_div 20 (by norm_num)).comp hD
  have hL : Tendsto (fun M : ℕ => log2 ((⌈2 * D M⌉₊ : ℝ) + 1) / D M) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_log2_mul_div 4 (by norm_num)).comp hD)
    · filter_upwards [hD.eventually (eventually_ge_atTop (1 : ℝ))] with M h
      apply div_nonneg
      · unfold log2
        exact div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌈2 * D M⌉₊ : ℝ) by positivity]))
          (Real.log_nonneg (by norm_num))
      · linarith
    · filter_upwards [hD.eventually (eventually_ge_atTop (1 : ℝ))] with M h
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply log2_mono_of_pos (by positivity)
      have hf := Nat.ceil_lt_add_one (show 0 ≤ 2 * D M by linarith)
      linarith
  have h4 := tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
  have hc := tendsto_const_nhds (x := 2*c) |>.div_atTop hD
  have h := hK.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hL) |>.add h4 |>.add hc
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hD.eventually (eventually_gt_atTop (0 : ℝ)), eventually_gt_atTop (0 : ℕ)] with M hM hM₀
  have hMn : (M : ℝ) ≠ 0 := by positivity
  change log2 (20*D M) / D M + 2 * (log2 ((⌈2 * D M⌉₊ : ℝ) + 1) / D M) + 4 / M +
      2*c / D M = bucketingOverhead M (log2 (20 * D M)) c / D M
  unfold bucketingOverhead D
  field_simp [show log2 (M : ℝ) ≠ 0 from hM.ne',hMn]

private theorem factors_scale_pos {d i a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hia : 0 < i+a) (hib : 0 < i+b) (ht : 0 < 2*i+a+b) :
    privateFactor i a b = privateFactor (i/d) (a/d) (b/d) ∧
      jointFactor i a b = jointFactor (i/d) (a/d) (b/d) := by
  have hab : 0 < a+b := add_pos ha hb
  have h₁ : 0 < i/d+a/d := by rw [← add_div]; exact div_pos hia hd
  have h₂ : 0 < i/d+b/d := by rw [← add_div]; exact div_pos hib hd
  have h₃ : 0 < a/d+b/d := add_pos (div_pos ha hd) (div_pos hb hd)
  have h₄ : 0 < 2*(i/d)+a/d+b/d := by
    convert div_pos ht hd using 1
    ring
  constructor
  · unfold privateFactor
    field_simp [hd.ne',ht.ne',h₄.ne']
  · simp only [jointFactor, ha.ne', hb.ne', (div_pos ha hd).ne', (div_pos hb hd).ne', or_self,
      ite_false]
    field_simp [hd.ne', hia.ne', hib.ne', hab.ne', h₁.ne', h₂.ne', h₃.ne']

/-- Both extraction factors are continuous at the limiting positive conditional entropies.
Their maximum is exactly the equal-marginal curve there. -/
private theorem tendsto_normalized_factors {ι : Type*} {l : Filter ι} {I A B : ι → ℝ}
    {t : ℝ} (ht : t ∈ Set.Ioo (1 : ℝ) 2)
    (hI : Tendsto I l (𝓝 (2-t))) (hA : Tendsto A l (𝓝 (t-1))) (hB : Tendsto B l (𝓝 (t-1))) :
    Tendsto (fun n => max (privateFactor (I n) (A n) (B n))
      (jointFactor (I n) (A n) (B n))) l (𝓝 (separationCurve t)) := by
  have hI₁ : 2-t+(t-1) = 1 := by ring
  have hD : 2*(2-t)+(t-1)+(t-1) = 2 := by ring
  have ha : 0 < t-1 := by linarith [ht.1]
  have hd : (t-1+(t-1))^2 ≠ 0 := by positivity
  have hpriv : Tendsto (fun n => privateFactor (I n) (A n) (B n)) l
      (𝓝 (privateFactor (2-t) (t-1) (t-1))) := by
    unfold privateFactor
    exact (hI.add hA |>.add hB).div
      ((tendsto_const_nhds.mul hI).add hA |>.add hB) (by rw [hD]; norm_num)
  have hprod : Tendsto (fun n => (I n + A n) * (I n + B n)) l (𝓝 (1 : ℝ)) := by
    simpa [hI₁] using (hI.add hA).mul (hI.add hB)
  have hJ := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (((hA.mul hB).div ((hA.add hB).pow 2) hd).mul
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hI.pow 2).div hprod one_ne_zero)))
  have hjoint : Tendsto (fun n => jointFactor (I n) (A n) (B n)) l
      (𝓝 (jointFactor (2-t) (t-1) (t-1))) := by
    have he₁ := hA.eventually (lt_mem_nhds ha)
    have he₂ := hB.eventually (lt_mem_nhds ha)
    simp only [jointFactor, ha.ne', or_self, ite_false, hI₁, mul_one]
    exact hJ.congr' (by
      filter_upwards [he₁,he₂] with n h₁ h₂
      change 0 < A n at h₁
      change 0 < B n at h₂
      simp [h₁.ne',h₂.ne'])
  have hc := equalMarginalFactors (h := 1) (by norm_num) ⟨ht.1.le,ht.2.le⟩
  simp only [mul_one] at hc
  rw [← hc]
  exact hpriv.max hjoint

set_option maxHeartbeats 1400000 in
/-- The deterministic conclusion of Theorem 2 once the Erdős–Rényi graph estimates are established. -/
theorem randomGraph_operational_limit {t : ℝ} (ht : t ∈ Set.Ioo (1 : ℝ) 2)
    (G : (m : ℕ) → Finset (Fin (m+2) × Fin (m+2))) (hcard : ∀ m, 2 ≤ (G m).card)
    (hG : ∀ m, (G m).Nonempty)
    (hprofile : ∀ᶠ m in atTop, ∀ (S T : Finset (Fin (m+2))), (edgeRectangle (G m) S T).Nonempty →
      log2 ((edgeRectangle (G m) S T).card : ℝ) ≤
        densityProfile t (log2 (S.card : ℝ) / log2 (m+2 : ℕ))
          (log2 (T.card : ℝ) / log2 (m+2 : ℕ)) * log2 (m+2 : ℕ) +
          log2 (20 * log2 (m+2 : ℕ)))
    (hU : Tendsto (fun m => shannonEntropy (edgeSource (G m) (hG m)).fst / log2 (m+2 : ℕ)) atTop (𝓝 1))
    (hV : Tendsto (fun m => shannonEntropy (edgeSource (G m) (hG m)).snd / log2 (m+2 : ℕ)) atTop (𝓝 1))
    (hH : Tendsto (fun m => shannonEntropy (edgeSource (G m) (hG m)) / log2 (m+2 : ℕ)) atTop (𝓝 t)) :
    (∀ m, optimalBcTransmissionRatio (edgeSource (G m) (hG m)) (graphChannel (G m)) = 1) ∧
    Tendsto (fun m => separationRatio (edgeSource (G m) (hG m)) (graphChannel (G m)))
      atTop (𝓝 (separationCurve t)) ∧
    Tendsto (fun m => trivialSeparationRatio (edgeSource (G m) (hG m)) (graphChannel (G m)))
      atTop (𝓝 (separationCurve t)) := by
  let M (m : ℕ) := m+2
  let D (m : ℕ) := log2 (M m : ℝ)
  let P (m : ℕ) := edgeSource (G m) (hG m)
  let W (m : ℕ) := graphChannel (G m)
  let I (m : ℕ) := mutualInfo (P m)
  let A (m : ℕ) := shannonEntropy (P m) - shannonEntropy (P m).snd
  let B (m : ℕ) := shannonEntropy (P m) - shannonEntropy (P m).fst
  let R (m : ℕ) := separationRatio (P m) (W m)
  let T (m : ℕ) := trivialSeparationRatio (P m) (W m)
  have hM : Tendsto M atTop atTop := (tendsto_add_atTop_nat 2)
  have hM₀ (m : ℕ) : (2 : ℝ) ≤ M m := by exact_mod_cast (show 2 ≤ M m by dsimp [M]; omega)
  have hD (m : ℕ) : 0 < D m := log2_pos_of_one_lt (by linarith [hM₀ m])
  have hρ (m : ℕ) : optimalBcTransmissionRatio (P m) (W m) = 1 :=
    optimalBcTransmissionRatio_graph _ (hcard m)
  refine ⟨hρ,?_⟩
  have hPos (m : ℕ) : 0 < shannonEntropy (P m) := by
    dsimp only [P]
    rw [shannonEntropy_edgeSource]
    apply log2_pos_of_one_lt
    exact_mod_cast (show 1 < (G m).card from hcard m)
  have hOrder (m : ℕ) : T m ≤ R m := by
    let : Nonempty ↥(G m) := ⟨⟨(hG m).choose, (hG m).choose_spec⟩⟩
    exact trivialSeparationRatio_le (P m) (W m) (hPos m)
  have hI : Tendsto (fun m => I m / D m) atTop (𝓝 (2-t)) := by
    simp only [I, mutualInfo, sub_div, add_div]
    convert (hU.add hV).sub hH using 2
    norm_num
  have hA : Tendsto (fun m => A m / D m) atTop (𝓝 (t-1)) := by simpa [A,P,D,M,sub_div] using hH.sub hV
  have hB : Tendsto (fun m => B m / D m) atTop (𝓝 (t-1)) := by simpa [B,P,D,M,sub_div] using hH.sub hU
  have hlow := tendsto_normalized_factors ht hI hA hB
  have hLower : ∀ᶠ m in atTop, max (privateFactor (I m / D m) (A m / D m) (B m / D m))
      (jointFactor (I m / D m) (A m / D m) (B m / D m)) ≤ T m := by
    have hp : 0 < t-1 := by linarith [ht.1]
    filter_upwards [hA.eventually (lt_mem_nhds hp),hB.eventually (lt_mem_nhds hp)] with m ha hb
    have ha' : 0 < A m := (div_pos_iff_of_pos_right (hD m)).mp ha
    have hb' : 0 < B m := (div_pos_iff_of_pos_right (hD m)).mp hb
    have hi : 0 ≤ I m := mutualInfo_nonneg _
    obtain ⟨h₁,h₂⟩ := factors_scale_pos (hD m) ha' hb' (by linarith) (by linarith) (by linarith)
    rw [← h₁, ← h₂]
    let : Nonempty ↥(G m) := ⟨⟨(hG m).choose,(hG m).choose_spec⟩⟩
    have h := operational_trivial_separation_lower (P m) (W m) (hPos m) (by rw [hρ]; norm_num)
    rwa [hρ, div_one] at h
  let a := 3-t
  let c := a/2
  let c' := 1/a
  let K (m : ℕ) := log2 (20 * D m)
  have ht' : t ∈ Set.Icc (1 : ℝ) 2 := ⟨ht.1.le,ht.2.le⟩
  have ha : 0 < a := by dsimp [a]; linarith [ht.2]
  have hc : c ∈ Set.Icc (1/2 : ℝ) 1 := by constructor <;> dsimp [c,a] <;> linarith [ht.1,ht.2]
  have hc' : c' ∈ Set.Icc (1/2 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ ha).mpr (by dsimp [a]; linarith [ht.1]),
      (div_le_one ha).mpr (by dsimp [a]; linarith [ht.2])⟩
  have he := tunedDensityPenalty ht'
  let N (m : ℕ) := (a + densityPenalty t c) + bucketingOverhead (M m) (K m) c / D m
  let E (m : ℕ) := a * (shannonEntropy (P m) / D m - densityPenalty t c' -
    bucketingOverhead (M m) (K m) c' / D m)
  have hN : Tendsto N atTop (𝓝 (a + densityPenalty t c)) := by
    simpa [N] using tendsto_const_nhds.add ((tendsto_randomGraph_bucketingOverhead c).comp hM)
  have hE : Tendsto E atTop (𝓝 2) := by
    have h := tendsto_const_nhds (x := a) |>.mul
      ((hH.sub (tendsto_const_nhds (x := densityPenalty t c'))).sub
        ((tendsto_randomGraph_bucketingOverhead c').comp hM))
    simpa only [sub_zero, E, P, K, D, M, Function.comp_apply,
      show a * (t - densityPenalty t c') = 2 from he.1] using h
  have hHi : Tendsto (fun m => N m / E m) atTop (𝓝 (separationCurve t)) := by
    rw [← he.2]
    exact hN.div hE (by norm_num)
  have hUpper : ∀ᶠ m in atTop, R m ≤ N m / E m := by
    filter_upwards [hprofile,hE.eventually (lt_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with m hp hE₀
    change 0 < E m at hE₀
    have hcd₁ : (1+(2-t))/2 = c := by dsimp [c,a]; ring
    have hcd₂ : 1/(1+(2-t)) = c' := by dsimp [c',a]; ring_nf
    have hcd₀ : 1+(2-t) = a := by dsimp [a]; ring
    have hK : 0 ≤ K m := by
      have hD₁ : 1 ≤ D m := by
        have h := log2_mono_of_pos (show (0 : ℝ) < 2 by norm_num) (hM₀ m)
        simpa [D, log2, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h
      exact (log2_pos_of_one_lt (show 1 < 20 * D m by linarith)).le
    have h := graph_dyadic_separation_bound (G m) (hG m) (M m)
      (Fintype.card_fin _) (Fintype.card_fin _) (by dsimp [M]; omega)
      (densityProfile t) (densityProfile_mono_left t) (densityProfile_mono_right t)
      (densityProfile_zero ht') (K m) hK hp (2-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    dsimp only at h
    rw [hcd₁, hcd₂, hcd₀, profilePenalty_density ht' hc, profilePenalty_density ht' hc'] at h
    have hden : a * log2 ((G m).card : ℝ) - a *
        (densityPenalty t c' * D m + bucketingOverhead (M m) (K m) c') = E m * D m := by
      dsimp only [E]
      rw [show shannonEntropy (P m) = _ from shannonEntropy_edgeSource _ _]
      field_simp [(hD m).ne']
      ring
    have hnum : (2*c + densityPenalty t c) * D m + bucketingOverhead (M m) (K m) c =
        N m * D m := by
      dsimp only [N]
      rw [show 2*c = a by dsimp [c]; ring]
      field_simp [(hD m).ne']
    change 0 < a * log2 ((G m).card : ℝ) - a *
        (densityPenalty t c' * D m + bucketingOverhead (M m) (K m) c') →
      R m ≤ ((2*c + densityPenalty t c) * D m + bucketingOverhead (M m) (K m) c) /
        (a * log2 ((G m).card : ℝ) - a *
        (densityPenalty t c' * D m + bucketingOverhead (M m) (K m) c')) at h
    rw [hden,hnum,mul_div_mul_right _ _ (hD m).ne'] at h
    exact h (mul_pos hE₀ (hD m))
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hHi
    (hLower.mono (fun m hm => hm.trans (hOrder m))) hUpper,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hHi hLower
      (hUpper.mono (fun m hm => (hOrder m).trans hm))⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
