import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BitErrorDecay
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BlockMapRisk
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.WeightShells

/-! The eventual block-MAP error bound derived from list decoding. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Filter Finset
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter (bhatt bhatt_nonneg)
open scoped BigOperators Topology

private noncomputable local instance codeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := Fintype.ofFinite _

private noncomputable def decayScale (m : ℕ) : ℝ := Real.sqrt (m:ℝ) * log2 (m:ℝ)

private theorem order_window_for_all_positive_dimensions (r : ℕ → ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      r m ≤ m ∧ |(r m : ℝ) - (m : ℝ)/2| ≤ K*Real.sqrt (m : ℝ) := by
  obtain ⟨K,hK,hE⟩ := eventual_order_window_of_binomial_rate_limit r hρ hρ₁ hr hLim
  obtain ⟨M,hM⟩ := eventually_atTop.mp hE
  refine ⟨max K (M:ℝ), hK.trans (le_max_left _ _), fun m hm => ⟨hr m hm, ?_⟩⟩
  have hs := Real.sqrt_nonneg (m:ℝ)
  by_cases h : M ≤ m
  · exact (hM m h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  · have hmM : (m:ℝ) ≤ (M:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    have hRM : (r m:ℝ) ≤ (m:ℝ) := by exact_mod_cast hr m hm
    have hR0 : 0 ≤ (r m:ℝ) := by positivity
    have hSq : 1 ≤ Real.sqrt (m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    apply (show |(r m:ℝ)-(m:ℝ)/2| ≤ (m:ℝ) by rw [abs_le]; constructor <;> linarith).trans
    exact hmM.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hSq))

private theorem eventually_list_cutoff {r : ℕ → ℕ} {K u : ℝ} (hu : 0 < u)
    (hOrder : ∀ m : ℕ, 1 ≤ m → |(r m : ℝ) - (m : ℝ)/2| ≤ K*Real.sqrt (m : ℝ)) :
    ∀ᶠ m : ℕ in atTop, let L := ⌈u*decayScale m⌉₊
      1 ≤ L ∧ L ≤ r m ∧ r m < m ∧ (m:ℝ)/4 ≤ ((m-r m : ℕ):ℝ) := by
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hQuart : Tendsto (fun m : ℕ => (m:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (8:ℕ), hSqrt.eventually_ge_atTop (8*K),
    hQuart.eventually_ge_atTop (16*u/Real.log 2)] with m hm hK hQ
  let t := (m:ℝ)^(1/4:ℝ)
  let x := Real.sqrt (m:ℝ)
  let L := ⌈u*decayScale m⌉₊
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm₈ : (8:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans hm₁
  have hx : 0 < x := Real.sqrt_pos.mpr hm₀
  have ht : 0 < t := Real.rpow_pos_of_pos hm₀ _
  have hx₂ : x^2 = (m:ℝ) := Real.sq_sqrt hm₀.le
  have ht₂ : t^2 = x := by
    dsimp [t,x]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have ht₄ : t^4 = (m:ℝ) := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, ht₂, hx₂]
  have hSep : K*x ≤ (m:ℝ)/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hK hx.le, hx₂]
  have hR := abs_le.mp (hOrder m (by omega))
  have hrlt : r m < m := by exact_mod_cast (show (r m:ℝ) < (m:ℝ) by linarith [hR.2])
  have hScale : 0 < decayScale m := mul_pos hx (div_pos (Real.log_pos hm₁) hLn)
  have hLog : Real.log (m:ℝ) ≤ 4*t := by
    rw [← ht₄, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos ht]
  have hLb : u*decayScale m ≤ (m:ℝ)/4 := by
    dsimp [decayScale, log2]
    simp only [← mul_div_assoc]
    apply (div_le_iff₀ hLn).mpr
    change u*(x*Real.log (m:ℝ)) ≤ (m:ℝ)/4*Real.log 2
    have hTerm := mul_le_mul_of_nonneg_left hLog (mul_nonneg hu.le hx.le)
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLn).mp hQ) (mul_nonneg ht.le hx.le)
    change 16*u*(t*x) ≤ t*Real.log 2*(t*x) at hh
    have he : t*Real.log 2*(t*x) = Real.log 2*(m:ℝ) := by
      rw [show t*Real.log 2*(t*x) = Real.log 2 * (t^2*x) by ring, ht₂, ← sq, hx₂]
    rw [he] at hh
    nlinarith only [hTerm, hh]
  have hL : (L:ℝ) < u*decayScale m+1 := Nat.ceil_lt_add_one (mul_nonneg hu.le hScale.le)
  refine ⟨Nat.one_le_ceil_iff.mpr (mul_pos hu hScale), ?_, hrlt, ?_⟩
  · exact_mod_cast (show (L:ℝ) ≤ (r m:ℝ) by linarith [hR.1])
  · rw [Nat.cast_sub hrlt.le]
    linarith [hR.2]

private theorem eventually_shell_bound {r : ℕ → ℕ} {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)/4 ≤ ((m-r m:ℕ):ℝ) →
      (m:ℝ) * Real.exp (-α*(2:ℝ)^(m-r m)) ≤ (2:ℝ)^(-u*decayScale m) := by
  let c := Real.log 2 / 4
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let M := 6*(u+1)/(α*c^3)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop (max 1 n)] with m hm hGap
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from (le_max_left _ _).trans hm)
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  have hM : M ≤ (m:ℝ) := hn.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  have hLog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg hm₁
  have hLogUp : Real.log (m:ℝ) ≤ (m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hm₀]
  have hxUp : Real.sqrt (m:ℝ) ≤ (m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hm₀.le, by nlinarith [mul_le_mul_of_nonneg_right hm₁ hm₀.le]⟩
  have hPow : Real.exp (c*(m:ℝ)) ≤ (2:ℝ)^(m-r m) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    dsimp [c]
    nlinarith only [mul_le_mul_of_nonneg_right hGap (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have hTaylor : (c*(m:ℝ))^3 / 6 ≤ Real.exp (c*(m:ℝ)) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c*(m:ℝ)) (by positivity) 3
  have hDominates : (u+1)*(m:ℝ)^2 ≤ α*(2:ℝ)^(m-r m) := by
    calc
      _ ≤ α*((c*(m:ℝ))^3/6) := by
        have hh := (div_le_iff₀ (mul_pos hα (pow_pos hc _))).mp hM
        have hl := mul_le_mul_of_nonneg_right hh (sq_nonneg (m:ℝ))
        nlinarith only [hl]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTaylor.trans hPow) hα.le
  have hLogTerm : u*Real.sqrt (m:ℝ)*Real.log (m:ℝ)+Real.log (m:ℝ) ≤ (u+1)*(m:ℝ)^2 := by
    have hh := mul_le_mul hxUp hLogUp hLog hm₀.le
    have hh' := mul_le_mul_of_nonneg_left hh hu.le
    nlinarith only [hh', hLogUp, mul_le_mul_of_nonneg_right hm₁ hm₀.le]
  rw [← Real.exp_log hm₀, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.mpr
  unfold decayScale log2
  have he : Real.log 2 * (-u * (Real.sqrt (m:ℝ) * (Real.log (m:ℝ)/Real.log 2))) =
      -u * Real.sqrt (m:ℝ) * Real.log (m:ℝ) := by field_simp
  rw [he]
  linarith [hLogTerm.trans hDominates]

private theorem list_miss_scale {m L : ℕ} (hL : L < m) {u : ℝ}
    (hCeil : (L:ℝ) < u*decayScale m+1) {p : ℝ} (hp : p ≤ (2:ℝ)^(-2*u*decayScale m)) :
    ((2:ℝ)^m / (↑(2^(m-L-1):ℕ):ℝ)) * p ≤ 4*(2:ℝ)^(-u*decayScale m) := by
  have hPower : (2:ℝ)^m / (↑(2^(m-L-1):ℕ):ℝ) = (2:ℝ)^(L+1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (div_eq_iff (by positivity)).mpr
    rw [← pow_add, show L+1+(m-L-1) = m by omega]
  rw [hPower]
  calc
    _ ≤ (2:ℝ)^(L+1) * (2:ℝ)^(-2*u*decayScale m) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (2:ℝ)^(u*decayScale m+2) * (2:ℝ)^(-2*u*decayScale m) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), show u*decayScale m+2 + -2*u*decayScale m =
        2 + -u*decayScale m by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_ofNat]
      norm_num

set_option maxHeartbeats 800000 in
/-- The finite list bound and weight enumerator give the eventual block bound
with the same constant as the input extrinsic bit-error bound. -/
theorem reed_muller_block_error_of_bit_error {k : ℕ} (W : DMC Bool (Fin k)) (r : ℕ → ℕ)
    (hInfo : 0 < W.mutualInfo ProbDist.uniform)
    {K c₀ : ℝ} (hK : 0 ≤ K) (hc₀ : 0 < c₀)
    (hOrder : ∀ m : ℕ, 1 ≤ m → r m ≤ m ∧
      |(r m : ℝ) - (m : ℝ)/2| ≤ K*Real.sqrt (m : ℝ))
    (hBit : ∀ᶠ m : ℕ in atTop, extrinsicBitError (m := m) (r := r m) W ≤
      (2:ℝ)^(-c₀ * Real.sqrt (m:ℝ) * log2 (m:ℝ))) :
    ∀ᶠ m : ℕ in atTop, rmOptimalBlockError (m := m) (r := r m) W ≤
      5*(2:ℝ)^(-(c₀/2) * Real.sqrt (m:ℝ) * log2 (m:ℝ)) := by
  classical
  let u := c₀/2
  have hu : 0 < u := half_pos hc₀
  let B := bhatt W
  have hB₀ : 0 ≤ B := bhatt_nonneg W
  have hB₁ : B < 1 := (bhattacharyya_lt_one_iff_uniformMI_pos W).mpr hInfo
  let L (m : ℕ) : ℕ := ⌈u * decayScale m⌉₊
  have hL := eventually_list_cutoff hu (fun m hm => (hOrder m hm).2)
  change ∀ᶠ m : ℕ in atTop, rmOptimalBlockError (m := m) (r := r m) W ≤
    5*(2:ℝ)^(-u * Real.sqrt (m:ℝ) * log2 (m:ℝ))
  have hShell : ∀ᶠ m : ℕ in atTop,
      (∑ f : reedMullerCode m (r m),
        if f ≠ 0 ∧ rmWordWeight f.val ≤ 2^(m-L m) then B^rmWordWeight f.val else 0) ≤
      (2:ℝ)^(-u*decayScale m) := by
    by_cases hb : B = 0
    · filter_upwards with m
      rw [hb, rm_competitor_shell_sum_zero]
      positivity
    have hb' : 0 < B := lt_of_le_of_ne hB₀ (Ne.symm hb)
    have hLn : Real.log B < 0 := Real.log_neg hb' hB₁
    have hδ : 0 < -log2 B/4 :=
      div_pos (neg_pos.mpr (div_neg_of_neg_of_pos hLn (Real.log_pos (by norm_num)))) (by norm_num)
    obtain ⟨m₂, _, he⟩ := reed_muller_directional_derivative_weight_enumerator r hK hu hOrder hδ
    filter_upwards [eventually_ge_atTop m₂, hL, eventually_shell_bound (r := r) hu (show 0 < -(Real.log B/4) by linarith)]
      with m hm hCut hUpper
    obtain ⟨hL₁,hLr,hrm,hq⟩ := hCut
    have hWeight := rm_competitor_shell_sum hL₁ hLr hrm hb' hB₁ (fun ℓ hℓ hℓr => he m hm ℓ
      (by rw [mul_assoc]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hℓ)) hℓr)
    exact hWeight.trans (by simpa only [neg_neg] using hUpper hq)
  filter_upwards [eventually_ge_atTop (1:ℕ), hL, hBit, hShell] with m hm hCut hp hW
  obtain ⟨hL₁,hLr,hrm,_⟩ := hCut
  have hLM : L m < m := hLr.trans_lt hrm
  let R := 2^(m-L m-1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRR : R+R = 2^(m-L m) := by
    dsimp [R]
    rw [← Nat.mul_two, ← pow_succ, show (m-L m-1)+1 = m-L m by omega]
  have hp' : extrinsicBitError (m := m) (r := r m) W ≤ (2:ℝ)^(-2*u*decayScale m) := by
    convert hp using 2
    dsimp [decayScale,u]
    ring
  have hLc : (L m:ℝ) < u*decayScale m+1 := by
    apply Nat.ceil_lt_add_one
    exact mul_nonneg hu.le (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.log_nonneg (by exact_mod_cast hm))
      (Real.log_pos (by norm_num)).le))
  have hMiss := (extrinsicHardWord_list_miss_le (m := m) (r := r m) W hR).trans (list_miss_scale hLM hLc hp')
  have hList := rmListDecoder_error_le (m := m) (r := r m) W R
  rw [hRR] at hList
  apply (rmOptimalBlockError_le W (rmListDecoder (r := r m) W R)).trans (hList.trans _)
  have hSum := add_le_add hMiss hW
  rw [show -u * Real.sqrt (m:ℝ) * log2 (m:ℝ) = -u*decayScale m by dsimp [decayScale]; ring]
  have hEq : 4*(2:ℝ)^(-u*decayScale m)+(2:ℝ)^(-u*decayScale m) = 5*(2:ℝ)^(-u*decayScale m) := by ring
  have hSumInst (A B : Fintype (JointState m (r m) k)) (f : JointState m (r m) k → ℝ) :
      (∑ a ∈ @univ _ A, f a) = ∑ a ∈ @univ _ B, f a := by
    rw [Subsingleton.elim A B]
  convert hSum.trans_eq hEq using 1
  congr 1
  exact hSumInst _ _ _

/-- Theorem 1 using the same positive exponent constant in both inequalities. -/
theorem reed_muller_bit_and_block_map_decay {k : ℕ} (W : DMC Bool (Fin k)) (r : ℕ → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρI : ρ < W.mutualInfo ProbDist.uniform)
    (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      extrinsicBitError (m := m) (r := r m) W ≤ (2:ℝ)^(-c₀ * Real.sqrt (m:ℝ) * log2 (m:ℝ)) ∧
      rmOptimalBlockError (m := m) (r := r m) W ≤ 5*(2:ℝ)^(-(c₀/2) * Real.sqrt (m:ℝ) * log2 (m:ℝ)) := by
  obtain ⟨c₀,hc₀,m₁,_,hBit⟩ := reed_muller_extrinsic_bit_map_error_decay W r hρ hρI hr hLim
  have hInfo : 0 < W.mutualInfo ProbDist.uniform := hρ.trans hρI
  have hMI := InfoTheory.Known.dmc_mutualInfo_le_log_card_input W ProbDist.uniform
  have hOne : log2 (Fintype.card Bool:ℝ) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num)).ne'
  have hρ₁ : ρ < 1 := hρI.trans_le (hMI.trans hOne.le)
  obtain ⟨K,hK,hOrder⟩ := order_window_for_all_positive_dimensions r hρ hρ₁ hr hLim
  have hB := reed_muller_block_error_of_bit_error W r hInfo hK hc₀ hOrder
    ((eventually_ge_atTop m₁).mono hBit)
  obtain ⟨m₂,hBlock⟩ := eventually_atTop.mp hB
  refine ⟨c₀,hc₀,max 1 (max m₁ m₂),le_max_left _ _, fun m hm => ⟨?_,?_⟩⟩
  · exact hBit m ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  · exact hBlock m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))

/-- The final assertion of Theorem 1(2). The prefactor five can be
absorbed into any strict reduction of the exponent constant. -/
theorem eventual_block_decay_prefactor_absorb {p : ℕ → ℝ} {v u : ℝ} (_hu : 0 < u) (huv : u < v)
    (h : ∀ᶠ m : ℕ in atTop, p m ≤ 5*(2:ℝ)^(-v*Real.sqrt (m:ℝ)*log2 (m:ℝ))) :
    ∀ᶠ m : ℕ in atTop, p m ≤ (2:ℝ)^(-u*Real.sqrt (m:ℝ)*log2 (m:ℝ)) := by
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop (2:ℕ), hSqrt.eventually_ge_atTop (3/(v-u))]
    with m hp hm hs
  have hL : 1 ≤ log2 (m:ℝ) := by
    unfold log2
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hm)
  have hA : 3 ≤ (v-u)*Real.sqrt (m:ℝ)*log2 (m:ℝ) := by
    have hs' := (div_le_iff₀ (sub_pos.mpr huv)).mp hs
    exact (by linarith [mul_comm (v-u) (Real.sqrt (m:ℝ))] : 3 ≤ (v-u)*Real.sqrt (m:ℝ)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  apply hp.trans
  calc
    _ ≤ (2:ℝ)^(3:ℝ) * (2:ℝ)^(-v*Real.sqrt (m:ℝ)*log2 (m:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num [Real.rpow_ofNat]
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hA])

/-- Theorem 1 in full, including every smaller positive exponent in the last clause. -/
theorem reed_muller_map_error_decay {k : ℕ} (W : DMC Bool (Fin k)) (r : ℕ → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρI : ρ < W.mutualInfo ProbDist.uniform)
    (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
        extrinsicBitError (m := m) (r := r m) W ≤ (2:ℝ)^(-c₀ * Real.sqrt (m:ℝ) * log2 (m:ℝ)) ∧
        rmOptimalBlockError (m := m) (r := r m) W ≤ 5*(2:ℝ)^(-(c₀/2) * Real.sqrt (m:ℝ) * log2 (m:ℝ))) ∧
      ∀ u : ℝ, 0 < u → u < c₀/2 → ∀ᶠ m : ℕ in atTop,
        rmOptimalBlockError (m := m) (r := r m) W ≤ (2:ℝ)^(-u*Real.sqrt (m:ℝ)*log2 (m:ℝ)) := by
  obtain ⟨c₀,hc₀,m₀,hm₀,hBoth⟩ := reed_muller_bit_and_block_map_decay W r hρ hρI hr hLim
  refine ⟨c₀,hc₀,⟨m₀,hm₀,hBoth⟩, fun u hu hu' => ?_⟩
  exact eventual_block_decay_prefactor_absorb hu hu' ((eventually_ge_atTop m₀).mono fun m hm => (hBoth m hm).2)

run_cmd do
  for result in #[``reed_muller_block_error_of_bit_error, ``reed_muller_bit_and_block_map_decay,
      ``eventual_block_decay_prefactor_absorb, ``reed_muller_map_error_decay] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
