import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.FiniteGap
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.RateAsymptotic
import Mathlib.Analysis.Asymptotics.Theta

/-! The minimal finite truncation satisfying the LDPC decoding criterion. -/

open Asymptotics Filter Finset
open scoped Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The first admissible integer at which a positive loss drops below the target gap. -/
noncomputable def firstLossBelow (loss : ℕ → ℝ) (m₀ : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, m₀ ≤ m ∧ loss m < ε then Nat.find h else 0

private theorem firstLossBelow_spec {loss : ℕ → ℝ} {m₀ : ℕ} {ε : ℝ}
    (h : ∃ m : ℕ, m₀ ≤ m ∧ loss m < ε) :
    m₀ ≤ firstLossBelow loss m₀ ε ∧ loss (firstLossBelow loss m₀ ε) < ε := by
  classical
  simpa only [firstLossBelow, dif_pos h] using Nat.find_spec h

private theorem firstLossBelow_le {loss : ℕ → ℝ} {m₀ m : ℕ} {ε : ℝ}
    (hm : m₀ ≤ m ∧ loss m < ε) : firstLossBelow loss m₀ ε ≤ m := by
  classical
  have h : ∃ n : ℕ, m₀ ≤ n ∧ loss n < ε := ⟨m, hm⟩
  simpa only [firstLossBelow, dif_pos h] using Nat.find_min' h hm

private theorem reciprocalLoss_log_error {c : ℝ} (hc : 0 < c) (a : ℕ) (loss : ℕ → ℝ)
    (h : (fun m : ℕ => loss m - c / Real.log ((a : ℝ) + m)) =O[atTop]
      (fun m : ℕ => (Real.log ((a : ℝ) + m) ^ 2)⁻¹)) :
    ∃ B > 0, ∀ᶠ m : ℕ in atTop,
      0 < loss m ∧ |Real.log ((a : ℝ) + m) - c / loss m| ≤ B := by
  let T : ℕ → ℝ := fun m => Real.log ((a : ℝ) + m)
  have hT : Tendsto T atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨D, hD, hb⟩ := isBigO_iff'.mp h
  refine ⟨2 * D / c, by positivity, ?_⟩
  filter_upwards [hb, hT.eventually (eventually_gt_atTop (2 * D / c))] with m hm hTm
  have hTpos : 0 < T m := (by positivity : 0 < 2 * D / c).trans hTm
  have habs : |loss m - c / T m| ≤ D * ((T m)^2)⁻¹ := by
    change ‖loss m - c / T m‖ ≤ D * ‖((T m)^2)⁻¹‖ at hm
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((T m)^2)⁻¹)] using hm
  have hres : |loss m * T m - c| ≤ D / T m := by
    have heq : (loss m - c / T m) * T m = loss m * T m - c := by
      rw [sub_mul, div_mul_cancel₀ _ hTpos.ne']
    rw [← heq, abs_mul, abs_of_pos hTpos]
    refine (mul_le_mul_of_nonneg_right habs hTpos.le).trans_eq ?_
    field_simp [hTpos.ne']
  have hhalf : D / T m ≤ c / 2 := by
    have hm' := (div_lt_iff₀ hc).mp hTm
    apply (div_le_iff₀ hTpos).mpr
    linarith only [hm']
  have hmul : c / 2 ≤ loss m * T m := by linarith only [(abs_le.mp hres).1, hhalf]
  have hloss : 0 < loss m := pos_of_mul_pos_left (by linarith only [hmul, hc]) hTpos.le
  refine ⟨hloss, ?_⟩
  have heq : T m - c / loss m = (loss m * T m - c) / loss m := by
    rw [sub_div, mul_comm (loss m), mul_div_cancel_right₀ _ hloss.ne']
  rw [heq, abs_div, abs_of_pos hloss, div_le_iff₀ hloss]
  refine hres.trans ?_
  apply (div_le_iff₀ hTpos).mpr
  rw [mul_assoc]
  exact (show D = (2 * D / c) * (c / 2) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hmul (by positivity))

private theorem firstLossBelow_exponential (a m₀ : ℕ) (loss : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (hloss : ∀ m ≥ m₀, 0 < loss m)
    (h : (fun m : ℕ => loss m - c / Real.log ((a : ℝ) + m)) =O[atTop]
      (fun m : ℕ => (Real.log ((a : ℝ) + m) ^ 2)⁻¹)) :
    ∃ b > 0, ∃ B > 0, ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      b * Real.exp (c / ε) ≤ (a : ℝ) + firstLossBelow loss m₀ ε ∧
      (a : ℝ) + firstLossBelow loss m₀ ε ≤ B * Real.exp (c / ε) := by
  obtain ⟨E, hE, hlarge⟩ := reciprocalLoss_log_error hc a loss h
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hlarge
  let M₁ := max m₀ (max 1 m₁)
  have hcut {m : ℕ} (hm : M₁ ≤ m) :=
    hm₁ m ((le_max_right 1 m₁).trans ((le_max_right m₀ _).trans hm))
  let t : ℝ → ℝ := fun ε => c / ε + E + 1
  let cand : ℝ → ℕ := fun ε => ⌈Real.exp (t ε)⌉₊
  have hT : Tendsto t (𝓝[>] (0 : ℝ)) atTop := by
    have ht := Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have h' := tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ E ht)
    simpa only [t, div_eq_mul_inv] using h'
  have hCand : Tendsto cand (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp hT)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ m ∈ range M₁, m₀ ≤ m → ε < loss m := by
    apply (eventually_all_finset _).mpr
    intro m _
    by_cases hm : m₀ ≤ m
    · exact ((gt_mem_nhds (hloss m hm)).filter_mono nhdsWithin_le_nhds).mono fun _ he _ => he
    · exact Eventually.of_forall (fun _ hmp => (hm hmp).elim)
  refine ⟨Real.exp (-E), Real.exp_pos _, Real.exp (E + 1) + ((a : ℝ) + 1),
    by positivity, ?_⟩
  filter_upwards [hCand.eventually (eventually_ge_atTop M₁), hsmall,
    self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hεcand hεsmall hε
  have hεpos : 0 < ε := hε
  have hcl := hcut hεcand
  have hlogcand : t ε ≤ Real.log ((a : ℝ) + cand ε) := by
    rw [← Real.log_exp (t ε)]
    apply Real.log_le_log (Real.exp_pos _)
    exact (Nat.le_ceil (Real.exp (t ε))).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hcand : m₀ ≤ cand ε ∧ loss (cand ε) < ε := by
    refine ⟨(le_max_left _ _).trans hεcand, ?_⟩
    have hh := (abs_le.mp hcl.2).2
    have hrec : c / ε < c / loss (cand ε) := by
      dsimp [t] at hlogcand
      linarith only [hh, hlogcand]
    have hmul := (div_lt_div_iff₀ hεpos hcl.1).mp hrec
    exact (mul_lt_mul_iff_right₀ hc).mp hmul
  let n := firstLossBelow loss m₀ ε
  have hn := firstLossBelow_spec (show ∃ m : ℕ, m₀ ≤ m ∧ loss m < ε from ⟨cand ε, hcand⟩)
  have hnM : M₁ ≤ n := by
    by_contra! hbad
    exact hn.2.not_gt (hεsmall n (mem_range.mpr hbad) hn.1)
  have hnl := hcut hnM
  have hnCand : n ≤ cand ε := firstLossBelow_le hcand
  have hlogLower : c / ε - E ≤ Real.log ((a : ℝ) + n) := by
    have hrec := div_le_div_of_nonneg_left hc.le hnl.1 hn.2.le
    linarith only [hrec, (abs_le.mp hnl.2).1]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr
    ((Nat.succ_le_of_lt (Nat.zero_lt_one)).trans ((le_max_left 1 m₁).trans
      ((le_max_right m₀ _).trans hnM)))
  have hMinPos : 0 < (a : ℝ) + n := by positivity
  constructor
  · have hlow := Real.exp_le_exp.mpr hlogLower
    rw [Real.exp_log hMinPos, sub_eq_add_neg, Real.exp_add, mul_comm] at hlow
    exact hlow
  · have hceil := (Nat.ceil_lt_add_one (Real.exp_pos (t ε)).le).le
    have hExp : 1 ≤ Real.exp (c / ε) := Real.one_le_exp (by positivity)
    have ha : 0 ≤ (a : ℝ) + 1 := by positivity
    calc
      _ ≤ (a : ℝ) + cand ε := add_le_add_right (Nat.cast_le.mpr hnCand) _
      _ ≤ (a : ℝ) + (Real.exp (t ε) + 1) := add_le_add_right hceil _
      _ = Real.exp (E + 1) * Real.exp (c / ε) + ((a : ℝ) + 1) := by
        dsimp [t]
        rw [add_assoc (c / ε) E 1, Real.exp_add, mul_comm]
        ring
      _ ≤ _ := by rw [add_mul]; linarith only [mul_le_mul_of_nonneg_left hExp ha]

private theorem firstLossBelow_theta (a m₀ : ℕ) (loss : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (hloss : ∀ m ≥ m₀, 0 < loss m)
    (h : (fun m : ℕ => loss m - c / Real.log ((a : ℝ) + m)) =O[atTop]
      (fun m : ℕ => (Real.log ((a : ℝ) + m) ^ 2)⁻¹)) :
    (fun ε : ℝ => (a : ℝ) + firstLossBelow loss m₀ ε) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => Real.exp (c / ε)) := by
  obtain ⟨b, hb, B, _, hh⟩ := firstLossBelow_exponential a m₀ loss hc hloss h
  constructor
  · refine IsBigO.of_bound B (hh.mono fun ε hε => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) + firstLossBelow loss m₀ ε
      by positivity), abs_of_pos (Real.exp_pos (c / ε))] using hε.2
  · refine IsBigO.of_bound b⁻¹ (hh.mono fun ε hε => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (c / ε)),
      abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) + firstLossBelow loss m₀ ε by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hb]
    simpa only [mul_comm] using hε.1

private theorem firstLossBelow_atTop_log_product (a m₀ : ℕ) (loss : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (hloss : ∀ m ≥ m₀, 0 < loss m)
    (h : (fun m : ℕ => loss m - c / Real.log ((a : ℝ) + m)) =O[atTop]
      (fun m : ℕ => (Real.log ((a : ℝ) + m) ^ 2)⁻¹)) :
    Tendsto (firstLossBelow loss m₀) (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (fun ε : ℝ => ε * Real.log ((a : ℝ) + firstLossBelow loss m₀ ε))
        (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  obtain ⟨b, hb, B, hB, hh⟩ := firstLossBelow_exponential a m₀ loss hc hloss h
  have hz : Tendsto (fun ε : ℝ => c / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hc
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  constructor
  · have hexp := Tendsto.const_mul_atTop hb (Real.tendsto_exp_atTop.comp hz)
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hh, hexp.eventually (eventually_ge_atTop ((a : ℝ) + n))] with ε hε hlarge
    exact_mod_cast (le_of_add_le_add_left (hlarge.trans hε.1))
  · have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlo := (hε.mul_const (Real.log b)).const_add c
    have hup := (hε.mul_const (Real.log B)).const_add c
    simp only [zero_mul, add_zero] at hlo hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [hh, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε' hεpos
      have hp : 0 < ε := hεpos
      have hlog := Real.log_le_log (mul_pos hb (Real.exp_pos (c / ε))) hε'.1
      rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      rw [mul_add, mul_div_cancel₀ _ hp.ne'] at hmul
      simpa only [add_comm] using hmul
    · filter_upwards [hh, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε' hεpos
      have hp : 0 < ε := hεpos
      have hpM : 0 < (a : ℝ) + firstLossBelow loss m₀ ε :=
        (mul_pos hb (Real.exp_pos (c / ε))).trans_le hε'.1
      have hlog := Real.log_le_log hpM hε'.2
      rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      rw [mul_add, mul_div_cancel₀ _ hp.ne'] at hmul
      simpa only [add_comm] using hmul

private theorem tendsto_checkIntegral_rescaled_truncation (R : ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    Tendsto (fun m : ℕ => ((j₀ - 1 : ℕ) + m : ℝ) * checkIntegral R j₀ m /
      Real.log ((j₀ - 1 : ℕ) + m : ℝ)) atTop (𝓝 1) := by
  let a : ℝ := (j₀ - 1 : ℕ)
  let M : ℕ → ℝ := fun m => a + m
  have hmRatio : Tendsto (fun m : ℕ => M m / (m : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) a).add_const 1
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    simp [M, add_div, div_self (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)]
  have hlogMdiff : Tendsto (fun m : ℕ => Real.log (M m) - Real.log (m : ℝ)) atTop (𝓝 0) := by
    simpa [M, Function.comp_def, add_comm] using
      (Real.tendsto_log_comp_add_sub_log a).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogRatio : Tendsto (fun m : ℕ => Real.log (M m) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    have h := (hlogMdiff.div_atTop hlogm).add_const 1
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
    have hl := (Real.log_pos (by exact_mod_cast hm : 1 < (m : ℝ))).ne'
    change (Real.log (M m) - Real.log (m : ℝ)) / Real.log (m : ℝ) + 1 = _
    rw [sub_div, div_self hl, sub_add_cancel]
  have h := ((tendsto_checkIntegral_rescaled R hj₀).mul hmRatio).div hlogRatio one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hmp : 1 < (m : ℝ) := by exact_mod_cast hm
  have hl := (Real.log_pos hmp).ne'
  have hM : 1 < M m := hmp.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  change ((m : ℝ) * checkIntegral R j₀ m / Real.log (m : ℝ) * (M m / m)) /
    (Real.log (M m) / Real.log (m : ℝ)) = M m * checkIntegral R j₀ m / Real.log (M m)
  field_simp [hl, (Real.log_pos hM).ne', (zero_lt_one.trans hmp).ne']

/-- Capacity gap left by the strict entropy descent certificate of the finite
pair at truncation $M=j_0-1+m$. -/
noncomputable def finiteRateLoss (R : ℝ) (j₀ : ℕ) (N : ℕ → ℕ) (m : ℕ) : ℝ :=
  (1 - R) - (N m : ℝ) * m / (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ))

/-- The normalized loss criterion in the scaling theorem is the manuscript's
strict inequality for the finite degree pair. -/
theorem finiteRateLoss_lt_iff_criterion {R : ℝ} (hR : 0 < R) (j₀ : ℕ)
    (N : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (ε : ℝ) :
    finiteRateLoss R j₀ N m < ε ↔
      ((1 - R) - ε) * checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ) / m < (N m : ℝ) := by
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hZ := hmp.trans_le (checkNormalizer_ge hR j₀ m)
  have hM : 0 < ((j₀ - 1 : ℕ) + m : ℝ) := by positivity
  rw [finiteRateLoss, sub_lt_comm, lt_div_iff₀ (mul_pos hZ hM), div_lt_iff₀ hmp, mul_assoc]


/-- Proposition 1 for the actual exact-rate sequence. The minimization is
over all truncations from the chosen cutoff, and the limiting comparison
uses the original truncation parameter and check-node integral. -/
theorem exactRate_minimalTruncation_degreeScaling {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ K m₀ : ℕ} (hj₀ : 1 ≤ j₀) (hK : 2 ≤ K) (hm₀ : 1 < m₀)
    (N : ℕ → ℕ) (θ : ℕ → ℝ)
    (hexact : ∀ m ≥ m₀, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      mixedDesignRate R j₀ m K (N m) (θ m) = R) :
    let q := 1 - R
    let c := q * exactRateLoss R j₀ K
    let loss := finiteRateLoss R j₀ N
    let m := firstLossBelow loss m₀
    let M : ℝ → ℝ := fun ε => (j₀ - 1 : ℕ) + m ε
    0 < c ∧
    ((fun n : ℕ => loss n - c / Real.log ((j₀ - 1 : ℕ) + n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log ((j₀ - 1 : ℕ) + n : ℝ) ^ 2)⁻¹)) ∧
    (∀ ε > 0, m₀ ≤ m ε ∧ loss (m ε) < ε ∧
      (∀ n ≥ m₀, loss n < ε → m ε ≤ n) ∧
      (mixedIntegral K (N (m ε)) (θ (m ε)))⁻¹ = q * (checkIntegral R j₀ (m ε))⁻¹) ∧
    M =Θ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => Real.exp (c / ε)) ∧
    (fun ε : ℝ => (checkIntegral R j₀ (m ε))⁻¹) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => ε * Real.exp (c / ε)) := by
  dsimp only
  let q := 1 - R
  let c := q * exactRateLoss R j₀ K
  let a : ℕ := j₀ - 1
  let loss := finiteRateLoss R j₀ N
  let m := firstLossBelow loss m₀
  let M : ℝ → ℝ := fun ε => (a : ℝ) + m ε
  have hc : 0 < c := mul_pos (sub_pos.mpr hR') (exactRateLoss_pos hR hR' hj₀ K)
  have he := (eventually_ge_atTop m₀).mono hexact
  have hpositive (n : ℕ) (hn : m₀ ≤ n) : 0 < loss n := by
    rcases hexact n hn with ⟨hN, hθ, hrate⟩
    exact sub_pos.mpr (exactRate_finiteGap hR hR' hj₀ (by omega : 0 < n)
      (by omega : 1 ≤ K) hN hθ hrate)
  have herror : (fun n : ℕ => loss n - c / Real.log ((a : ℝ) + n)) =O[atTop]
      (fun n : ℕ => (Real.log ((a : ℝ) + n) ^ 2)⁻¹) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (exactRateRatio_log_expansion hR hR' hj₀ K N θ he)
    refine IsBigO.of_bound C (hC.mono fun n hn => ?_)
    have heq : loss n - c / Real.log ((a : ℝ) + n) =
        -((N n : ℝ) * n / (checkNormalizer R j₀ n * ((j₀ - 1 : ℕ) + n : ℝ)) -
        (q - c / Real.log ((a : ℝ) + n))) := by unfold loss finiteRateLoss q; ring
    rw [heq, norm_neg]
    exact hn
  have hΘ := firstLossBelow_theta a m₀ loss hc hpositive herror
  rcases firstLossBelow_atTop_log_product a m₀ loss hc hpositive herror with ⟨hm, hlog⟩
  have hJ := (tendsto_checkIntegral_rescaled_truncation R hj₀).comp hm
  have hdeg : Tendsto (fun ε : ℝ => (ε * M ε) / (checkIntegral R j₀ (m ε))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have hl := hlog.mul hJ
    simp only [mul_one] at hl
    refine hl.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop (1 : ℕ))] with ε hε
    have hmp : 1 < (m ε : ℝ) := by exact_mod_cast hε
    have hpM : 1 < M ε := hmp.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hL := (Real.log_pos hpM).ne'
    change (ε * Real.log (M ε)) * (M ε * checkIntegral R j₀ (m ε) / Real.log (M ε)) = _
    rw [div_inv_eq_mul]
    field_simp [hL]
  have hΘdeg := (isTheta_of_div_tendsto_nhds_ne_zero hdeg hc.ne').trans
    (by simpa only [mul_comm] using (isTheta_refl (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ))).mul hΘ)
  refine ⟨hc, herror, ?_, hΘ, hΘdeg⟩
  intro ε hε
  have hr := (tendsto_exactRateRatio hR' hj₀ K N θ he).eventually
    (lt_mem_nhds (show q - ε < q by linarith))
  have hfound : ∃ n, m₀ ≤ n ∧ loss n < ε := by
    obtain ⟨n, hn, hcrit⟩ := ((eventually_ge_atTop m₀).and hr).exists
    refine ⟨n, hn, ?_⟩
    change q - ε < (N n : ℝ) * n /
      (checkNormalizer R j₀ n * ((j₀ - 1 : ℕ) + n : ℝ)) at hcrit
    change q - (N n : ℝ) * n / (checkNormalizer R j₀ n * ((j₀ - 1 : ℕ) + n : ℝ)) < ε
    linarith only [hcrit]
  have hs := firstLossBelow_spec hfound
  rcases hexact (m ε) hs.1 with ⟨hN, hθ, hrate⟩
  exact ⟨hs.1, hs.2, fun n hn hgap => firstLossBelow_le ⟨hn, hgap⟩,
    exactRate_averageDegreeIdentity hR' hN hθ hrate⟩

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
