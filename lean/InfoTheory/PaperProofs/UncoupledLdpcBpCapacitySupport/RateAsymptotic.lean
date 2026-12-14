import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.RateMatching
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Basic

/-! Leading exact-rate asymptotics for the manuscript's finite degree distributions. -/

open Asymptotics Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

private theorem shiftedReciprocalSum (a m : ℕ) :
    ∑ i ∈ range m, (1 : ℝ) / ((a : ℝ) + i + 1) =
      (harmonic (a + m) : ℝ) - (harmonic a : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show a + (m + 1) = (a + m) + 1 by omega, harmonic_succ]
    push_cast
    ring

/-- The flat integral's exact harmonic-number expression in Lemma 7. -/
theorem flatIntegral_harmonic (K N : ℕ) :
    flatIntegral K N = ((harmonic (K + N) : ℝ) - (harmonic K : ℝ)) / N := by
  rw [flatIntegral, shiftedReciprocalSum]

/-- The exact harmonic-number expression for the numerator of the check integral in Lemma 7. -/
theorem checkIntegral_harmonic (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (m : ℕ) :
    checkIntegral R j₀ m =
      ((harmonic (j₀ + m) : ℝ) - (harmonic j₀ : ℝ) +
        (2 * (j₀ : ℝ)^2 / R^j₀) * (1 / (j₀ : ℝ) - 1 / ((j₀ : ℝ) + m))) /
      checkNormalizer R j₀ m := by
  unfold checkIntegral
  congr 1
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  have hj (i : ℕ) : 0 < (j₀ : ℝ) + i := by
    exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hj₀) (Nat.cast_nonneg i)
  calc
    _ = ∑ i ∈ range m, ((1 : ℝ) / ((j₀ : ℝ) + i + 1) +
        C * (1 / ((j₀ : ℝ) + i) - 1 / ((j₀ : ℝ) + (i + 1 : ℕ)))) := by
      apply sum_congr rfl
      intro i _
      rw [checkWeight]
      push_cast
      change (1 + C / ((j₀ : ℝ) + i)) / ((j₀ : ℝ) + i + 1) = _
      rw [← add_assoc (j₀ : ℝ) (i : ℝ) 1]
      field_simp [(hj i).ne', show (j₀ : ℝ) + i + 1 ≠ 0 by linarith [hj i]]
      ring
    _ = _ := by
      rw [sum_add_distrib, shiftedReciprocalSum, ← mul_sum]
      rw [Finset.sum_range_sub' (fun i : ℕ => 1 / ((j₀ : ℝ) + i)) m]
      simp [C]

private theorem checkNormalizer_div_terms_eq (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    {m : ℕ} (hm : 0 < m) :
    checkNormalizer R j₀ m / m - 1 =
      (2 * (j₀ : ℝ)^2 / R^j₀) * flatIntegral (j₀ - 1) m := by
  have hshift (i : ℕ) : (j₀ : ℝ) + i = ((j₀ - 1 : ℕ) : ℝ) + i + 1 := by
    rw [Nat.cast_sub hj₀]
    push_cast
    ring
  simp only [checkNormalizer, checkWeight, flatIntegral, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one, add_div]
  rw [div_self (Nat.cast_ne_zero.mpr hm.ne'), add_sub_cancel_left, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hshift i, mul_one_div]

/-- The normalizer divided by the number of retained check exponents tends to one. -/
theorem tendsto_checkNormalizer_div_terms (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    Tendsto (fun m : ℕ => checkNormalizer R j₀ m / (m : ℝ)) atTop (𝓝 1) := by
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  have h := ((tendsto_flatIntegral (j₀ - 1)).const_mul C).const_add 1
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp (checkNormalizer_div_terms_eq R hj₀ hm).symm)

private theorem tendsto_shiftedHarmonic_sub_log (a : ℕ) :
    Tendsto (fun m : ℕ => (harmonic (a + m) : ℝ) - Real.log m) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have ha : Tendsto (fun m : ℕ => m + a) atTop atTop := tendsto_add_atTop_nat a
  have hb := Real.tendsto_harmonic_sub_log.comp ha
  have hc := (Real.tendsto_log_comp_add_sub_log (a : ℝ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_zero] using (hb.add hc).congr (by
    intro m
    simp only [Function.comp_def, Nat.cast_add, Nat.add_comm a m]
    ring)

private theorem tendsto_flatIntegral_rescaled (K : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) * flatIntegral K m / Real.log m) atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv := ((tendsto_shiftedHarmonic_sub_log K).sub_const (harmonic K : ℝ)).div_atTop hlog
  have h := hdiv.const_add 1
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  rw [flatIntegral_harmonic]
  field_simp [hm₀.ne', hl]
  ring

/-- The check polynomial integral is asymptotic to the logarithm of the number of terms divided by that number. -/
theorem tendsto_checkIntegral_rescaled (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    Tendsto (fun m : ℕ => (m : ℝ) * checkIntegral R j₀ m / Real.log m) atTop (𝓝 1) := by
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => 1 / ((j₀ : ℝ) + m)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hcorr := (hinv.const_sub (1 / (j₀ : ℝ))).const_mul C
  have hnum := ((((tendsto_shiftedHarmonic_sub_log j₀).sub_const
    (harmonic j₀ : ℝ)).add hcorr).div_atTop hlog).const_add 1
  simp only [add_zero] at hnum
  have hlim := hnum.div (tendsto_checkNormalizer_div_terms R hj₀) one_ne_zero
  simp only [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  rw [checkIntegral_harmonic R hj₀]
  change (_ / (checkNormalizer R j₀ m / m)) =
    (m : ℝ) * ((_ + C * _) / checkNormalizer R j₀ m) / Real.log m
  rw [div_div_eq_mul_div]
  by_cases hz : checkNormalizer R j₀ m = 0
  · simp [hz]
  · field_simp [hz, hm₀.ne', hl]
    ring

private theorem tendsto_checkIntegral_div_flat_floor
    (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun m : ℕ => checkIntegral R j₀ m / flatIntegral K ⌊b * (m : ℝ)⌋₊)
      atTop (𝓝 b) := by
  let n : ℕ → ℕ := fun m => ⌊b * (m : ℝ)⌋₊
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_mul_atTop b hb
  have hr : Tendsto (fun m : ℕ => (n m : ℝ) / m) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogratio : Tendsto (fun m : ℕ => Real.log (n m : ℝ) / Real.log (m : ℝ))
      atTop (𝓝 1) := by
    have h := ((hr.log hb.ne').div_atTop hlog).const_add 1
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ), hn.eventually (eventually_gt_atTop (1 : ℕ))]
      with m hm hnm
    have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn₀ : 0 < (n m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
    rw [Real.log_div hn₀.ne' hm₀.ne']
    field_simp [hl]
    ring
  have hflat := (tendsto_flatIntegral_rescaled K).comp hn
  have hlim := (((tendsto_checkIntegral_rescaled R hj₀).div hflat one_ne_zero).mul hr).div
    hlogratio one_ne_zero
  simp only [div_one, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ), hn.eventually (eventually_gt_atTop (1 : ℕ))]
    with m hm hnm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn₀ : 0 < (n m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  have hln : Real.log (n m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hnm)).ne'
  have hf := (flatIntegral_pos K (show 0 < n m by omega)).ne'
  change (((m : ℝ) * checkIntegral R j₀ m / Real.log (m : ℝ)) /
    ((n m : ℝ) * flatIntegral K (n m) / Real.log (n m : ℝ)) *
    ((n m : ℝ) / (m : ℝ))) / (Real.log (n m : ℝ) / Real.log (m : ℝ)) =
    checkIntegral R j₀ m / flatIntegral K (n m)
  field_simp [hm₀.ne', hn₀.ne', hl, hln, hf]

private theorem exactRate_flat_bracket {R : ℝ} (hR : R < 1)
    {j₀ m K N : ℕ} {θ : ℝ} (hN : 1 ≤ N) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hr : mixedDesignRate R j₀ m K N θ = R) :
    flatIntegral K (N + 1) < checkIntegral R j₀ m / (1 - R) ∧
      checkIntegral R j₀ m / (1 - R) ≤ flatIntegral K N := by
  rw [← (mixedIntegral_rate_iff hR hN hθ).mp hr, mixedIntegral]
  have hgap := sub_pos.mpr (flatIntegral_strictAntiOn K hN
    (show N + 1 ∈ Set.Ici 1 from Set.mem_Ici.mpr (by omega)) (by omega))
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr hθ.2) hgap]
  · nlinarith only [mul_nonneg hθ.1 hgap.le]

/-- Along any eventually exact-rate choice of lengths, the variable block
length divided by the number of check terms tends to the target redundancy. -/
theorem tendsto_exactRateLength_div_terms {R : ℝ} (hR : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => (N m : ℝ) / m) atTop (𝓝 (1 - R)) := by
  let q := 1 - R
  have hq : 0 < q := sub_pos.mpr hR
  have comparison (b : ℝ) (hb : 0 < b) :=
    tendsto_checkIntegral_div_flat_floor R hj₀ K hb
  have floorRatio (b : ℝ) (hb : 0 < b) :
      Tendsto (fun m : ℕ => (⌊b * (m : ℝ)⌋₊ : ℝ) / m) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hbq⟩ := exists_between (max_lt ha hq :
      max a 0 < q)
    have hb : 0 < b := (le_max_right a 0).trans_lt hab
    have hab' : a < b := (le_max_left a 0).trans_lt hab
    let n : ℕ → ℕ := fun m => ⌊b * (m : ℝ)⌋₊
    have hn := tendsto_nat_floor_mul_atTop b hb
    filter_upwards [hexact, (comparison b hb).eventually (gt_mem_nhds hbq),
      (floorRatio b hb).eventually (lt_mem_nhds hab'), eventually_gt_atTop (0 : ℕ),
      hn.eventually (eventually_ge_atTop 1)] with m h hcmp haf hm hn₀
    rcases h with ⟨hN, hθ, hr⟩
    have H := exactRate_flat_bracket hR hN hθ hr
    have hf : 0 < flatIntegral K (n m) := flatIntegral_pos K hn₀
    have hcomp : checkIntegral R j₀ m / q < flatIntegral K (n m) := by
      exact (div_lt_iff₀ hq).mpr (by
        simpa [mul_comm] using (div_lt_iff₀ hf).mp hcmp)
    have hindex : n m ≤ N m := by
      by_contra! hindex
      have hbound := (flatIntegral_strictAntiOn K).antitoneOn
        (show N m + 1 ∈ Set.Ici 1 from Set.mem_Ici.mpr (by omega)) (show n m ∈ Set.Ici 1 from hn₀)
        (show N m + 1 ≤ n m by omega)
      exact (hcomp.trans_le hbound).not_ge H.1.le
    exact haf.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hindex) (Nat.cast_nonneg m))
  · intro a ha
    obtain ⟨b, hqb, hba⟩ := exists_between ha
    have hb := hq.trans hqb
    let n : ℕ → ℕ := fun m => ⌊b * (m : ℝ)⌋₊
    have hn := tendsto_nat_floor_mul_atTop b hb
    filter_upwards [hexact, (comparison b hb).eventually (lt_mem_nhds hqb),
      (floorRatio b hb).eventually (gt_mem_nhds hba), eventually_gt_atTop (0 : ℕ),
      hn.eventually (eventually_ge_atTop 1)] with m h hcmp hfa hm hn₀
    rcases h with ⟨hN, hθ, hr⟩
    have H := exactRate_flat_bracket hR hN hθ hr
    have hf : 0 < flatIntegral K (n m) := flatIntegral_pos K hn₀
    have hcomp : flatIntegral K (n m) < checkIntegral R j₀ m / q := by
      exact (lt_div_iff₀ hq).mpr (by
        simpa [mul_comm] using (lt_div_iff₀ hf).mp hcmp)
    have hindex : N m ≤ n m := by
      by_contra! hindex
      have hbound := (flatIntegral_strictAntiOn K).antitoneOn
        (show n m ∈ Set.Ici 1 from hn₀) (show N m ∈ Set.Ici 1 from hN)
        (show n m ≤ N m by omega)
      exact hcomp.not_ge (H.2.trans hbound)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hindex) (Nat.cast_nonneg m)).trans_lt hfa

/-- The decoding certificate's exact-rate ratio tends to $1-R$.
This fixes a pair at each truncation and establishes the separate limit over
truncations that is used in part 2 of Theorem 1. -/
theorem tendsto_exactRateRatio {R : ℝ} (hR : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => (N m : ℝ) * m /
      (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m))) atTop (𝓝 (1 - R)) := by
  let a : ℝ := (j₀ - 1 : ℕ)
  have ha : Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have hshift : Tendsto (fun m : ℕ => ((j₀ - 1 : ℕ) + m : ℝ) / (m : ℝ))
      atTop (𝓝 1) := by
    have h := ha.add_const 1
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    simp [add_div, a, div_self (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)]
  have h := (tendsto_exactRateLength_div_terms hR hj₀ K N θ hexact).div
    ((tendsto_checkNormalizer_div_terms R hj₀).mul hshift) (by norm_num)
  simp only [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
  let M : ℝ := ((j₀ - 1 : ℕ) + m : ℝ)
  let Z := checkNormalizer R j₀ m
  change ((N m : ℝ) / m) / ((Z / m) * (M / m)) = (N m : ℝ) * m / (Z * M)
  rw [div_mul_div_comm, div_div_eq_mul_div]
  have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  congr 1
  calc
    _ = ((N m : ℝ) / m * m) * m := (mul_assoc _ _ _).symm
    _ = _ := by rw [div_mul_cancel₀ _ hm₀]

/-- There is a single eventually exact-rate sequence of finite degree pairs
whose certificate eventually holds for every fixed admissible entropy. -/
theorem exists_exactRateSequence_eventually_descent {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) :
    ∃ (N : ℕ → ℕ) (θ : ℕ → ℝ),
      (∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
        mixedDesignRate R j₀ m K (N m) (θ m) = R) ∧
      ∀ s < 1 - R, ∀ᶠ m in atTop,
        s * checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ) / m < (N m : ℝ) := by
  classical
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (eventually_exactRateMatch hR hR' hj₀ K)
  have hpair (m : ℕ) : ∃ p : ℕ × ℝ, m₀ ≤ m →
      1 ≤ p.1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ mixedDesignRate R j₀ m K p.1 p.2 = R := by
    by_cases hm : m₀ ≤ m
    · obtain ⟨p, hp, _⟩ := hm₀ m hm
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(1, 0), fun h => (hm h).elim⟩
  choose p hp using hpair
  let N := fun m => (p m).1
  let θ := fun m => (p m).2
  have hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R :=
    (eventually_ge_atTop m₀).mono hp
  refine ⟨N, θ, hexact, ?_⟩
  intro s hs
  have h := (tendsto_exactRateRatio hR' hj₀ K N θ hexact).eventually (lt_mem_nhds hs)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with m hm hmpos
  have hmm : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have hZ := hmm.trans_le (checkNormalizer_ge hR j₀ m)
  have hM : 0 < ((j₀ - 1 : ℕ) + m : ℝ) :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hmm
  change s < (N m : ℝ) * m / (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ)) at hm
  apply (div_lt_iff₀ hmm).mpr
  have hmul := (lt_div_iff₀ (mul_pos hZ hM)).mp hm
  linarith only [hmul]

/-- The logarithmic loss coefficient from Lemma 7 and Proposition 1. -/
noncomputable def exactRateLoss (R : ℝ) (j₀ K : ℕ) : ℝ :=
  (harmonic K : ℝ) - (harmonic j₀ : ℝ) + 2 * (j₀ : ℝ) / R^j₀ - Real.log (1 - R)

private theorem flatIntegral_adjacent_gap (K : ℕ) {N : ℕ} (hN : 0 < N) :
    flatIntegral K N - flatIntegral K (N + 1) ≤ flatIntegral K N / ((N : ℝ) + 1) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (N : ℝ) * flatIntegral K N = ∑ i ∈ range N, (1 : ℝ) / ((K : ℝ) + i + 1) := by
    rw [flatIntegral, mul_div_cancel₀ _ hn.ne']
  have hrec : ((N : ℝ) + 1) * flatIntegral K (N + 1) =
      (N : ℝ) * flatIntegral K N + 1 / ((K : ℝ) + N + 1) := by
    rw [hsum, flatIntegral, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity),
      sum_range_succ]
  rw [le_div_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
  nlinarith only [hrec, show 0 ≤ (1 : ℝ) / ((K : ℝ) + N + 1) by positivity]

private theorem tendsto_checkIntegral_centered {R : ℝ} (hR : 0 < R)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    Tendsto (fun m : ℕ => checkNormalizer R j₀ m * checkIntegral R j₀ m - Real.log m) atTop
      (𝓝 (Real.eulerMascheroniConstant - (harmonic j₀ : ℝ) +
        (2 * (j₀ : ℝ)^2 / R^j₀) / j₀)) := by
  have hinv : Tendsto (fun m : ℕ => 1 / ((j₀ : ℝ) + m)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ (j₀ : ℝ) tendsto_natCast_atTop_atTop)
  have hcorr := (hinv.const_sub (1 / (j₀ : ℝ))).const_mul (2 * (j₀ : ℝ)^2 / R^j₀)
  have hlim := ((tendsto_shiftedHarmonic_sub_log j₀).sub_const (harmonic j₀ : ℝ)).add hcorr
  simp only [sub_zero, mul_one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hz := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
  rw [checkIntegral_harmonic R hj₀, mul_div_cancel₀ _ hz]
  ring

private theorem tendsto_exactRateLength_atTop {R : ℝ} (hR : R < 1) {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) : Tendsto N atTop atTop := by
  have hq : 0 < 1 - R := sub_pos.mpr hR
  have hhalf : 0 < (1 - R) / 2 := by positivity
  have h := (tendsto_exactRateLength_div_terms hR hj₀ K N θ hexact).eventually
    (lt_mem_nhds (show (1 - R) / 2 < 1 - R by linarith))
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop hhalf tendsto_natCast_atTop_atTop)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with m hm hmpos
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hmpos)).mp hm).le

private theorem tendsto_exactRateLogLengthRatio {R : ℝ} (hR : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => Real.log (N m : ℝ) - Real.log m) atTop (𝓝 (Real.log (1 - R))) := by
  have h := (tendsto_exactRateLength_div_terms hR hj₀ K N θ hexact).log (sub_pos.mpr hR).ne'
  refine h.congr' ?_
  filter_upwards [hexact, eventually_gt_atTop (0 : ℕ)] with m hm hmpos
  exact Real.log_div (Nat.cast_ne_zero.mpr (by omega : N m ≠ 0)) (Nat.cast_ne_zero.mpr hmpos.ne')

private theorem tendsto_exactRateFlatGap {R : ℝ} (hR : R < 1) {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => (N m : ℝ) * (flatIntegral K (N m) -
      checkIntegral R j₀ m / (1 - R))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' ((tendsto_flatIntegral K).comp
    (tendsto_exactRateLength_atTop hR hj₀ K N θ hexact)) ?_ ?_
  · filter_upwards [hexact] with m hm
    have h := exactRate_flat_bracket hR hm.1 hm.2.1 hm.2.2
    exact mul_nonneg (Nat.cast_nonneg (N m)) (sub_nonneg.mpr h.2)
  · filter_upwards [hexact] with m hm
    have hn : 0 < N m := hm.1
    have h := exactRate_flat_bracket hR hm.1 hm.2.1 hm.2.2
    calc
      _ ≤ (N m : ℝ) * (flatIntegral K (N m) - flatIntegral K (N m + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left h.1.le _) (Nat.cast_nonneg _)
      _ ≤ (N m : ℝ) * (flatIntegral K (N m) / ((N m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (flatIntegral_adjacent_gap K hn) (Nat.cast_nonneg _)
      _ ≤ flatIntegral K (N m) := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [flatIntegral_pos K hn]

private theorem tendsto_rateCentered_divNormalizer {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => ((N m : ℝ) / checkNormalizer R j₀ m - (1 - R)) * Real.log m)
      atTop (𝓝 (-(1 - R) * exactRateLoss R j₀ K)) := by
  let q := 1 - R
  have hq : 0 < q := sub_pos.mpr hR'
  have hn := tendsto_exactRateLength_atTop hR' hj₀ K N θ hexact
  have hnc := (tendsto_exactRateLength_div_terms hR' hj₀ K N θ hexact).div
    (tendsto_checkNormalizer_div_terms R hj₀) one_ne_zero
  simp only [div_one] at hnc
  have hnorm : Tendsto (fun m : ℕ => (N m : ℝ) / checkNormalizer R j₀ m) atTop (𝓝 q) := by
    refine hnc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (N m : ℝ) / m / (checkNormalizer R j₀ m / m) = _
    rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0)]
  have hcent : Tendsto (fun m : ℕ => (N m : ℝ) * (checkIntegral R j₀ m / q) - Real.log m)
      atTop (𝓝 (Real.eulerMascheroniConstant - (harmonic K : ℝ) + Real.log q)) := by
    have hsub := (((tendsto_shiftedHarmonic_sub_log K).sub_const
      (harmonic K : ℝ)).comp hn).add (tendsto_exactRateLogLengthRatio hR' hj₀ K N θ hexact)
    have hlim := hsub.sub (tendsto_exactRateFlatGap hR' hj₀ K N θ hexact)
    simp only [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hexact] with m hm
    have hn₀ : (0 : ℝ) < N m := Nat.cast_pos.mpr hm.1
    simp only [Function.comp_def]
    rw [flatIntegral_harmonic, mul_sub, mul_div_cancel₀ _ hn₀.ne']
    dsimp [q]
    ring
  have hlim := (hcent.const_mul q).sub (hnorm.mul (tendsto_checkIntegral_centered hR hj₀))
  have hC : (2 * (j₀ : ℝ)^2 / R^j₀) / (j₀ : ℝ) = 2 * (j₀ : ℝ) / R^j₀ := by
    field_simp [show (j₀ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega : j₀ ≠ 0)]
  rw [hC, show q * (Real.eulerMascheroniConstant - (harmonic K : ℝ) + Real.log q) -
    q * (Real.eulerMascheroniConstant - (harmonic j₀ : ℝ) + 2 * (j₀ : ℝ) / R^j₀) =
    -q * exactRateLoss R j₀ K by unfold exactRateLoss; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hz := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
  change q * ((N m : ℝ) * (checkIntegral R j₀ m / q) - Real.log m) -
    ((N m : ℝ) / checkNormalizer R j₀ m) *
      (checkNormalizer R j₀ m * checkIntegral R j₀ m - Real.log m) = _
  field_simp [hq.ne', hz]
  ring

/-- The first logarithmic correction in Lemma 7, expressed as a scaled limit
at the exact truncation parameter $M$. -/
theorem tendsto_exactRateRatio_firstCorrection {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    Tendsto (fun m : ℕ => ((N m : ℝ) * m /
      (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ)) - (1 - R)) *
      Real.log ((j₀ - 1 : ℕ) + m : ℝ)) atTop (𝓝 (-(1 - R) * exactRateLoss R j₀ K)) := by
  let q := 1 - R
  let a : ℝ := (j₀ - 1 : ℕ)
  let M : ℕ → ℝ := fun m => a + m
  let X : ℕ → ℝ := fun m => (N m : ℝ) * m / (checkNormalizer R j₀ m * M m)
  have hX : Tendsto X atTop (𝓝 q) := tendsto_exactRateRatio hR' hj₀ K N θ hexact
  have hdiff : Tendsto (fun m => Real.log (M m) - Real.log (m : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, M, add_comm] using
      (Real.tendsto_log_comp_add_sub_log a).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hXm : Tendsto (fun m : ℕ => X m * (a * (Real.log (m : ℝ) / m))) atTop (𝓝 0) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using hX.mul (hlog.const_mul a)
  have hcent := tendsto_rateCentered_divNormalizer hR hR' hj₀ K N θ hexact
  have hlim := (hcent.sub hXm).add ((hX.sub_const q).mul hdiff)
  simp only [sub_zero, sub_self, zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hMp : 0 < M m := add_pos_of_nonneg_of_pos (by positivity) hmp
  have hz := (hmp.trans_le (checkNormalizer_ge hR j₀ m)).ne'
  change ((N m : ℝ) / checkNormalizer R j₀ m - q) * Real.log (m : ℝ) -
    X m * (a * (Real.log (m : ℝ) / m)) +
    (X m - q) * (Real.log (M m) - Real.log (m : ℝ)) =
    (X m - q) * Real.log (M m)
  dsimp only [X]
  field_simp [hmp.ne', hMp.ne', hz]
  dsimp [M]
  ring


/-! ## Quantitative remainders -/

private theorem isBigO_log_nat_div_nat :
    (fun m : ℕ => Real.log (m : ℝ) / m) =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  have h : Tendsto (fun m : ℕ => Real.log (m : ℝ)^2 / m) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  refine ((h.isBigO_one ℝ).mul (isBigO_refl (fun m : ℕ => (Real.log (m : ℝ))⁻¹) atTop)).congr' ?_
    (Eventually.of_forall (fun _ => one_mul _))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hl := (Real.log_pos (by exact_mod_cast hm : 1 < (m : ℝ))).ne'
  rw [sq (Real.log _), mul_div_assoc, mul_comm _ ((Real.log (m : ℝ))⁻¹), ← mul_assoc,
    inv_mul_cancel₀ hl, one_mul]

private theorem isBigO_inv_nat_log_div_nat :
    (fun m : ℕ => (m : ℝ)⁻¹) =O[atTop] (fun m : ℕ => Real.log (m : ℝ) / m) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 1
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℕ)]
    with m hm hmp
  have hmp' : (0 : ℝ) < m := Nat.cast_pos.mpr hmp
  simpa [Real.norm_eq_abs, abs_of_nonneg hmp'.le, abs_of_nonneg (zero_le_one.trans hm),
    one_div, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hmp'.le)

private theorem isBigO_inv_nat_inv_log :
    (fun m : ℕ => (m : ℝ)⁻¹) =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) :=
  isBigO_inv_nat_log_div_nat.trans isBigO_log_nat_div_nat

private theorem shifted_harmonic_error (a : ℕ) {m : ℕ} (hm : 0 < m) :
    |(harmonic (a + m) : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant| ≤
      ((a : ℝ) + 1) / m := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : a + m ≠ 0 := by omega
  have hLo := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (a + m)).le
  simp only [Real.eulerMascheroniSeq', hn, ite_false] at hLo
  have hLogLo : Real.log (m : ℝ) ≤ Real.log ((a + m : ℕ) : ℝ) :=
    Real.log_le_log hm₀ (Nat.cast_le.mpr (by omega))
  have hUp := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (a + m)).le
  simp only [Real.eulerMascheroniSeq, Nat.cast_add] at hUp
  have hLogUp := Real.log_le_sub_one_of_pos
    (div_pos (show 0 < (a : ℝ) + m + 1 by positivity) hm₀)
  rw [Real.log_div (by positivity) hm₀.ne'] at hLogUp
  have hev : (((a : ℝ) + m + 1) / m) - 1 = ((a : ℝ) + 1) / m := by
    field_simp
    ring
  rw [hev] at hLogUp
  rw [abs_of_nonneg (by linarith only [hLo, hLogLo])]
  linarith only [hUp, hLogUp]

private theorem isBigO_shifted_harmonic_error (a : ℕ) :
    (fun m : ℕ => (harmonic (a + m) : ℝ) - Real.log (m : ℝ) -
      Real.eulerMascheroniConstant) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  apply IsBigO.of_bound ((a : ℝ) + 1)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  simpa [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ m from Nat.cast_nonneg _)), div_eq_mul_inv]
    using shifted_harmonic_error a hm

private theorem isBigO_rescaled_integral {f : ℕ → ℝ}
    (h : Tendsto (fun m : ℕ => (m : ℝ) * f m / Real.log (m : ℝ)) atTop (𝓝 1)) :
    f =O[atTop] (fun m : ℕ => Real.log (m : ℝ) / m) := by
  refine ((h.isBigO_one ℝ).mul (isBigO_refl (fun m : ℕ => Real.log (m : ℝ) / m) atTop)).congr' ?_
    (Eventually.of_forall (fun _ => one_mul _))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  change (m : ℝ) * f m / Real.log (m : ℝ) * (Real.log (m : ℝ) / m) = f m
  have hl := (Real.log_pos (by exact_mod_cast hm : 1 < (m : ℝ))).ne'
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : m ≠ 0)
  field_simp [hl, hn]

private theorem isBigO_normalizer_div_terms_sub_one (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    (fun m : ℕ => checkNormalizer R j₀ m / m - 1) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  have h := (isBigO_rescaled_integral (tendsto_flatIntegral_rescaled (j₀ - 1))).trans
    isBigO_log_nat_div_nat
  refine (h.const_mul_left (2 * (j₀ : ℝ)^2 / R^j₀)).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact (checkNormalizer_div_terms_eq R hj₀ hm).symm

private theorem isBigO_checkIntegral_centered_error {R : ℝ} (hR : 0 < R)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    (fun m : ℕ => (checkNormalizer R j₀ m * checkIntegral R j₀ m - Real.log (m : ℝ)) -
      (Real.eulerMascheroniConstant - (harmonic j₀ : ℝ) + 2 * (j₀ : ℝ) / R^j₀)) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  have htail : (fun m : ℕ => (1 : ℝ) / ((j₀ : ℝ) + m)) =O[atTop]
      (fun m : ℕ => (m : ℝ)⁻¹) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 : ℝ) / ((j₀ : ℝ) + m) by positivity),
      abs_of_nonneg (inv_nonneg.mpr hmp.le), one_mul]
    rw [← one_div (m : ℝ)]
    exact one_div_le_one_div_of_le hmp (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  have h := ((isBigO_shifted_harmonic_error j₀).sub (htail.const_mul_left C)).trans
    isBigO_inv_nat_inv_log
  refine h.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hz := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
  have hC : C / (j₀ : ℝ) = 2 * (j₀ : ℝ) / R^j₀ := by
    dsimp [C]
    field_simp [show (j₀ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega : j₀ ≠ 0)]
  rw [checkIntegral_harmonic R hj₀, mul_div_cancel₀ _ hz, ← hC]
  change _ = (_ + C * _) - _ - (_ + C / (j₀ : ℝ))
  ring


private theorem isBigO_of_mul_log_tendsto {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun m : ℕ => f m * Real.log (m : ℝ)) atTop (𝓝 L)) :
    f =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  refine ((h.isBigO_one ℝ).mul (isBigO_refl (fun m : ℕ => (Real.log (m : ℝ))⁻¹) atTop)).congr' ?_
    (Eventually.of_forall (fun _ => one_mul _))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  change f m * Real.log (m : ℝ) * (Real.log (m : ℝ))⁻¹ = f m
  rw [mul_assoc, mul_inv_cancel₀ (Real.log_pos (by exact_mod_cast hm : 1 < (m : ℝ))).ne', mul_one]

private theorem abs_log_sub_log_le {x q : ℝ} (hq : 0 < q) (hx : q / 2 ≤ x) :
    |Real.log x - Real.log q| ≤ (2 / q) * |x - q| := by
  have xpos : 0 < x := (by positivity : 0 < q / 2).trans_le hx
  have hhigh := Real.log_le_sub_one_of_pos (div_pos xpos hq)
  have hlow := Real.log_le_sub_one_of_pos (div_pos hq xpos)
  rw [Real.log_div xpos.ne' hq.ne', show x / q - 1 = (x - q) / q by
    field_simp [hq.ne']] at hhigh
  rw [Real.log_div hq.ne' xpos.ne', show q / x - 1 = (q - x) / x by
    field_simp [xpos.ne']] at hlow
  rw [abs_le]
  constructor
  · have h : Real.log q - Real.log x ≤ |x - q| / (q / 2) := by
      have hsub : q - x ≤ |x - q| := by simpa [abs_sub_comm] using le_abs_self (q - x)
      exact hlow.trans ((div_le_div_of_nonneg_right hsub xpos.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hx))
    have heq : |x - q| / (q / 2) = (2 / q) * |x - q| := by field_simp
    linarith only [h, heq]
  · refine hhigh.trans ((div_le_div_of_nonneg_right (le_abs_self _) hq.le).trans ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv 2 q, mul_comm (|x - q|)]
    exact mul_le_mul_of_nonneg_right (by linarith only [inv_nonneg.mpr hq.le]) (abs_nonneg _)

private theorem isBigO_exactRateLogLengthRatio_error {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    (fun m : ℕ => Real.log (N m : ℝ) - Real.log (m : ℝ) - Real.log (1 - R)) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  let q := 1 - R
  let X : ℕ → ℝ := fun m => (N m : ℝ) / checkNormalizer R j₀ m
  let D : ℕ → ℝ := fun m => checkNormalizer R j₀ m / m
  have hq : 0 < q := sub_pos.mpr hR'
  have hX : (fun m => X m - q) =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) :=
    isBigO_of_mul_log_tendsto (tendsto_rateCentered_divNormalizer hR hR' hj₀ K N θ hexact)
  have hD : D =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (tendsto_checkNormalizer_div_terms R hj₀).isBigO_one ℝ
  have hXd : (fun m => (X m - q) * D m) =O[atTop] (fun m => (Real.log (m : ℝ))⁻¹) := by
    simpa only [mul_one] using hX.mul hD
  have hcomb := hXd.add ((isBigO_normalizer_div_terms_sub_one R hj₀).const_mul_left q)
  have hratio : (fun m : ℕ => (N m : ℝ) / m - q) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
    refine hcomb.congr' ?_ (Eventually.of_forall (fun _ => rfl))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hz := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
    change (X m - q) * D m + q * (D m - 1) = _
    dsimp [X, D]
    field_simp [hz, show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne']
    ring
  have hlimit := tendsto_exactRateLength_div_terms hR' hj₀ K N θ hexact
  have hlarge := hlimit.eventually (lt_mem_nhds (show q / 2 < q by linarith))
  have hlog : (fun m : ℕ => Real.log ((N m : ℝ) / m) - Real.log q) =O[atTop]
      (fun m : ℕ => (N m : ℝ) / m - q) := by
    apply IsBigO.of_bound (2 / q)
    filter_upwards [hlarge] with m hm
    simpa only [Real.norm_eq_abs] using abs_log_sub_log_le hq hm.le
  refine (hlog.trans hratio).congr' ?_ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [hexact, eventually_gt_atTop (0 : ℕ)] with m hm hmp
  rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega : N m ≠ 0)) (Nat.cast_ne_zero.mpr hmp.ne')]

private theorem isBigO_exactRateFlatGap {R : ℝ} (hR' : R < 1) {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    (fun m : ℕ => (N m : ℝ) * (flatIntegral K (N m) -
      checkIntegral R j₀ m / (1 - R))) =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  have hq : 0 < 1 - R := sub_pos.mpr hR'
  have hbound : (fun m : ℕ => (N m : ℝ) * (flatIntegral K (N m) -
      checkIntegral R j₀ m / (1 - R))) =O[atTop] checkIntegral R j₀ := by
    apply IsBigO.of_bound (2 / (1 - R))
    filter_upwards [hexact] with m hm
    have h := exactRate_flat_bracket hR' hm.1 hm.2.1 hm.2.2
    have hn₀ : (0 : ℝ) < N m := Nat.cast_pos.mpr hm.1
    have hn₁ : (1 : ℝ) ≤ N m := Nat.cast_le.mpr hm.1
    let F := flatIntegral K (N m)
    let C := checkIntegral R j₀ m
    have hF : 0 < F := flatIntegral_pos K hm.1
    have hC : 0 < C := (mul_pos (flatIntegral_pos K (by omega : 0 < N m + 1)) hq).trans
      ((lt_div_iff₀ hq).mp h.1)
    change ‖(↑(N m) : ℝ) * (F - C / (1 - R))‖ ≤ _ * ‖C‖
    have hgap : F - C / (1 - R) ≤ F / ((N m : ℝ) + 1) :=
      (sub_le_sub_left h.1.le _).trans (flatIntegral_adjacent_gap K hm.1)
    have hhalf : F / ((N m : ℝ) + 1) ≤ F / 2 :=
      div_le_div_of_nonneg_left hF.le (by norm_num) (by linarith)
    have hFbound : F ≤ 2 * (C / (1 - R)) := by linarith only [hgap.trans hhalf]
    have hnF : (N m : ℝ) * (F - C / (1 - R)) ≤ F := by
      refine (mul_le_mul_of_nonneg_left hgap hn₀.le).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hF]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hn₀.le (sub_nonneg.mpr h.2)), abs_of_pos hC]
    exact hnF.trans (by convert hFbound using 1; ring)
  exact hbound.trans ((isBigO_rescaled_integral (tendsto_checkIntegral_rescaled R hj₀)).trans
    isBigO_log_nat_div_nat)

private theorem isBigO_exactRateHarmonic_error {R : ℝ} (hR' : R < 1) {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    (fun m : ℕ => (harmonic (K + N m) : ℝ) - Real.log (N m : ℝ) -
      Real.eulerMascheroniConstant) =O[atTop] (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  let q := 1 - R
  have hq : 0 < q := sub_pos.mpr hR'
  have hlimit := tendsto_exactRateLength_div_terms hR' hj₀ K N θ hexact
  have hlarge := hlimit.eventually (lt_mem_nhds (show q / 2 < q by linarith))
  have hinv : (fun m : ℕ => (N m : ℝ)⁻¹) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
    apply IsBigO.of_bound (2 / q)
    filter_upwards [hexact, hlarge, eventually_gt_atTop (0 : ℕ)] with m hm hL hmp
    have hmp' : (0 : ℝ) < m := Nat.cast_pos.mpr hmp
    have hn : (0 : ℝ) < N m := Nat.cast_pos.mpr hm.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      abs_of_nonneg (inv_nonneg.mpr hmp'.le)]
    have h := one_div_le_one_div_of_le (by positivity : 0 < q / 2 * (m : ℝ))
      ((lt_div_iff₀ hmp').mp hL).le
    simpa [one_div, mul_inv_rev, mul_comm, div_eq_mul_inv] using h
  exact (((isBigO_shifted_harmonic_error K).comp_tendsto
    (tendsto_exactRateLength_atTop hR' hj₀ K N θ hexact)).trans hinv).trans
      isBigO_inv_nat_inv_log


private theorem isBigO_exactRateCentered_error {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    (fun m : ℕ => (N m : ℝ) * (checkIntegral R j₀ m / (1 - R)) - Real.log (m : ℝ) -
      (Real.eulerMascheroniConstant - (harmonic K : ℝ) + Real.log (1 - R))) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  have h := ((isBigO_exactRateHarmonic_error hR' hj₀ K N θ hexact).add
    (isBigO_exactRateLogLengthRatio_error hR hR' hj₀ K N θ hexact)).sub
    (isBigO_exactRateFlatGap hR' hj₀ K N θ hexact)
  refine h.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [hexact] with m hm
  have hn₀ : (0 : ℝ) < N m := Nat.cast_pos.mpr hm.1
  change _ + _ - (↑(N m) * (flatIntegral K (N m) - checkIntegral R j₀ m / (1 - R))) = _
  rw [flatIntegral_harmonic, mul_sub, mul_div_cancel₀ _ hn₀.ne']
  ring

private theorem log_natShift_diff_bounds (a : ℕ) {m : ℕ} (hm : 0 < m) :
    0 ≤ Real.log ((a : ℝ) + m) - Real.log (m : ℝ) ∧
      Real.log ((a : ℝ) + m) - Real.log (m : ℝ) ≤ (a : ℝ) / m := by
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM : 0 < (a : ℝ) + m := by positivity
  refine ⟨sub_nonneg.mpr (Real.log_le_log hmp (le_add_of_nonneg_left (Nat.cast_nonneg _))), ?_⟩
  have h := Real.log_le_sub_one_of_pos (div_pos hM hmp)
  rwa [Real.log_div hM.ne' hmp.ne', add_div, div_self hmp.ne', add_sub_cancel_right] at h

private theorem isBigO_log_natShift_diff (a : ℕ) :
    (fun m : ℕ => Real.log ((a : ℝ) + m) - Real.log (m : ℝ)) =O[atTop]
      (fun m : ℕ => (Real.log (m : ℝ))⁻¹) := by
  refine (IsBigO.of_bound (a : ℝ) ?_).trans isBigO_inv_nat_inv_log
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have h := log_natShift_diff_bounds a hm
  simpa [Real.norm_eq_abs, abs_of_nonneg h.1,
    abs_of_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ m from Nat.cast_nonneg _)), div_eq_mul_inv] using h.2

private theorem isBigO_inv_log_natShift (a : ℕ) :
    (fun m : ℕ => (Real.log (m : ℝ))⁻¹) =O[atTop]
      (fun m : ℕ => (Real.log ((a : ℝ) + m))⁻¹) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 2
  filter_upwards [hlog.eventually (eventually_ge_atTop (a : ℝ)), eventually_gt_atTop (1 : ℕ)]
    with m ha hm
  have hmp : 1 < (m : ℝ) := by exact_mod_cast hm
  have hL := Real.log_pos hmp
  have hM : 0 < Real.log ((a : ℝ) + m) :=
    Real.log_pos (hmp.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hd := (log_natShift_diff_bounds a (by omega : 0 < m)).2
  have hbound : (a : ℝ) / m ≤ a := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hmp.le)])
  have hfin : Real.log ((a : ℝ) + m) ≤ 2 * Real.log (m : ℝ) := by linarith only [hd, hbound, ha]
  simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le),
    abs_of_nonneg (inv_nonneg.mpr hM.le)]
  rw [← one_div (Real.log (m : ℝ)), ← one_div (Real.log ((a : ℝ) + m)), mul_one_div,
    div_le_div_iff₀ hL hM, one_mul]
  exact hfin

/-- The exact two-term rate-matching expansion of Lemma 7, including the
$O((\ln M)^{-2})$ remainder with the original truncation parameter. -/
theorem exactRateRatio_log_expansion {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    (fun m : ℕ => (N m : ℝ) * m /
      (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ)) -
      ((1 - R) - (1 - R) * exactRateLoss R j₀ K / Real.log ((j₀ - 1 : ℕ) + m : ℝ))) =O[atTop]
      (fun m : ℕ => (Real.log ((j₀ - 1 : ℕ) + m : ℝ) ^ 2)⁻¹) := by
  let q := 1 - R
  let a : ℕ := j₀ - 1
  let M : ℕ → ℝ := fun m => (a : ℝ) + m
  let X : ℕ → ℝ := fun m => (N m : ℝ) / checkNormalizer R j₀ m
  let Y : ℕ → ℝ := fun m => (N m : ℝ) * m / (checkNormalizer R j₀ m * M m)
  let T : ℕ → ℝ := fun m => Real.log (m : ℝ)
  let b := Real.eulerMascheroniConstant - (harmonic j₀ : ℝ) + 2 * (j₀ : ℝ) / R^j₀
  let d := Real.eulerMascheroniConstant - (harmonic K : ℝ) + Real.log q
  have hq : 0 < q := sub_pos.mpr hR'
  have hlimX := (tendsto_exactRateLength_div_terms hR' hj₀ K N θ hexact).div
    (tendsto_checkNormalizer_div_terms R hj₀) one_ne_zero
  have hX : Tendsto X atTop (𝓝 q) := by
    simp only [div_one] at hlimX
    refine hlimX.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (N m : ℝ) / m / (checkNormalizer R j₀ m / m) = _
    rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0)]
  have hY : Tendsto Y atTop (𝓝 q) :=
    tendsto_exactRateRatio hR' hj₀ K N θ hexact
  have hXerr : (fun m => X m - q) =O[atTop] (fun m => (T m)⁻¹) :=
    isBigO_of_mul_log_tendsto (tendsto_rateCentered_divNormalizer hR hR' hj₀ K N θ hexact)
  have hG := (isBigO_exactRateCentered_error hR hR' hj₀ K N θ hexact).const_mul_left q
  have hH : (fun m => X m *
      (checkNormalizer R j₀ m * checkIntegral R j₀ m - T m - b)) =O[atTop]
      (fun m => (T m)⁻¹) := by
    simpa only [one_mul] using (hX.isBigO_one ℝ).mul (isBigO_checkIntegral_centered_error hR hj₀)
  have hZ := hXerr.const_mul_left b
  have hscaledX : (fun m => (X m - q) * T m + q * exactRateLoss R j₀ K) =O[atTop]
      (fun m => (T m)⁻¹) := by
    refine ((hG.sub hH).sub hZ).congr' ?_ (Eventually.of_forall (fun _ => rfl))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hz := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
    change q * ((N m : ℝ) * (checkIntegral R j₀ m / q) - T m - d) -
      X m * (checkNormalizer R j₀ m * checkIntegral R j₀ m - T m - b) -
      b * (X m - q) = _
    dsimp [X, d, b, exactRateLoss]
    field_simp [hq.ne', hz]
    dsimp [q]
    ring
  have hYM : (fun m => (Y m - X m) * T m) =O[atTop] (fun m => (T m)⁻¹) := by
    have h := (hY.isBigO_one ℝ).mul (isBigO_log_nat_div_nat.const_mul_left (-(a : ℝ)))
    refine h.congr' ?_ (Eventually.of_forall (fun _ => one_mul _))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hMp : 0 < M m := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hmp
    have hz := (hmp.trans_le (checkNormalizer_ge hR j₀ m)).ne'
    change Y m * (-(a : ℝ) * (T m / m)) = _
    dsimp only [Y, X]
    field_simp [hmp.ne', hMp.ne', hz]
    dsimp [M]
    ring
  have hshift : (fun m => (Y m - q) * (Real.log (M m) - T m)) =O[atTop]
      (fun m => (T m)⁻¹) := by
    simpa only [one_mul] using ((hY.sub_const q).isBigO_one ℝ).mul (isBigO_log_natShift_diff a)
  have hscaledY : (fun m => (Y m - q) * Real.log (M m) + q * exactRateLoss R j₀ K) =O[atTop]
      (fun m => (Real.log (M m))⁻¹) := by
    refine (((hscaledX.add hYM).add hshift).trans (isBigO_inv_log_natShift a)).congr_left ?_
    intro m
    change (X m - q) * T m + q * exactRateLoss R j₀ K + (Y m - X m) * T m +
      (Y m - q) * (Real.log (M m) - T m) = _
    ring
  refine (hscaledY.mul (isBigO_refl (fun m => (Real.log (M m))⁻¹) atTop)).congr' ?_
    (Eventually.of_forall fun m => by change _ * _ = (_ ^ 2)⁻¹; rw [pow_two, mul_inv])
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hmp : 1 < (m : ℝ) := by exact_mod_cast hm
  have hl : Real.log (M m) ≠ 0 :=
    (Real.log_pos (hmp.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))).ne'
  change ((Y m - q) * Real.log (M m) + q * exactRateLoss R j₀ K) * (Real.log (M m))⁻¹ =
    Y m - (q - q * exactRateLoss R j₀ K / Real.log (M m))
  rw [add_mul, mul_assoc, mul_inv_cancel₀ hl, mul_one, ← div_eq_mul_inv]
  ring

/-- The manuscript's exact constant in the logarithmic rate loss is positive. -/
theorem exactRateLoss_pos {R : ℝ} (hR : 0 < R) (hR' : R < 1) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (K : ℕ) : 0 < exactRateLoss R j₀ K := by
  have hj₀p : (0 : ℝ) < j₀ := Nat.cast_pos.mpr hj₀
  have hH (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  have hjH : (harmonic j₀ : ℝ) ≤ j₀ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    calc
      _ ≤ ∑ i ∈ range j₀, (1 : ℝ) := by
        exact sum_le_sum fun i _ => inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos i))
      _ = _ := by simp
  have hRpow : R^j₀ ≤ 1 := pow_le_one₀ hR.le hR'.le
  have hC : (j₀ : ℝ) ≤ 2 * (j₀ : ℝ) / R^j₀ := by
    rw [le_div_iff₀ (pow_pos hR _)]
    nlinarith only [mul_nonneg hj₀p.le (sub_nonneg.mpr hRpow), hj₀p]
  have hlog : Real.log (1 - R) < 0 := Real.log_neg (sub_pos.mpr hR') (by linarith)
  unfold exactRateLoss
  linarith only [hH K, hjH, hC, hlog]

/-- Lemma 7 in full: a unique exact-rate pair at each sufficiently large
truncation, and its expansion with the specified positive loss coefficient. -/
theorem exactRateSequence_log_expansion {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) {K : ℕ} (_hK : 2 ≤ K) :
    0 < exactRateLoss R j₀ K ∧
      ∃ (N : ℕ → ℕ) (θ : ℕ → ℝ),
        (∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
          mixedDesignRate R j₀ m K (N m) (θ m) = R ∧
          ∀ (N' : ℕ) (θ' : ℝ), 1 ≤ N' → θ' ∈ Set.Ico (0 : ℝ) 1 →
            mixedDesignRate R j₀ m K N' θ' = R → (N', θ') = (N m, θ m)) ∧
        ((fun m : ℕ => (N m : ℝ) * m /
          (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ)) -
          ((1 - R) - (1 - R) * exactRateLoss R j₀ K /
            Real.log ((j₀ - 1 : ℕ) + m : ℝ))) =O[atTop]
          (fun m : ℕ => (Real.log ((j₀ - 1 : ℕ) + m : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨N, θ, hexact, _⟩ := exists_exactRateSequence_eventually_descent hR hR' hj₀ K
  refine ⟨exactRateLoss_pos hR hR' hj₀ K, N, θ, ?_,
    exactRateRatio_log_expansion hR hR' hj₀ K N θ hexact⟩
  filter_upwards [hexact, eventually_exactRateMatch hR hR' hj₀ K] with m hm hu
  obtain ⟨p, _, hp⟩ := hu
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
  intro N' θ' hN hθ hR''
  exact (hp (N', θ') ⟨hN, hθ, hR''⟩).trans (hp (N m, θ m) hm).symm

/-- The exact average-degree identity in Proposition 1 holds for every
exact-rate finite pair. -/
theorem exactRate_averageDegreeIdentity {R : ℝ} (hR' : R < 1)
    {j₀ m K N : ℕ} {θ : ℝ} (hN : 1 ≤ N) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hr : mixedDesignRate R j₀ m K N θ = R) :
    (mixedIntegral K N θ)⁻¹ = (1 - R) * (checkIntegral R j₀ m)⁻¹ := by
  rw [(mixedIntegral_rate_iff hR' hN hθ).mp hr, inv_div, div_eq_mul_inv]


end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
