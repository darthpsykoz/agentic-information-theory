import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PrefixShortening
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.TwoEndedScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn

/-! Finite code sizes and exact rounding in the list-deletion rate converse. -/

open Filter InfoTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finite set of all words of length `n`. -/
def wordsOfLength (n : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin n → α)).image List.ofFn

theorem mem_wordsOfLength {n : ℕ} {w : List α} :
    w ∈ wordsOfLength α n ↔ w.length = n := by
  constructor
  · rintro hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

@[simp]
theorem wordsOfLength_card (n : ℕ) :
    (wordsOfLength α n).card = Fintype.card α ^ n := by
  simp [wordsOfLength, Finset.card_image_of_injective, List.ofFn_injective]

/-- Achievable list-decodable code cardinalities at fixed blocklength, deletion
budget, and list size. -/
def listSizeSet (n t L : ℕ) : Set ℕ :=
  {m | ∃ C : Finset (List α), DeletionListDecodable C n t L ∧ C.card = m}

/-- Maximum size of a length-`n` list-decodable code at budget `t` and list size `L`. -/
noncomputable def maxDeletionListSize (n t L : ℕ) : ℕ :=
  sSup (listSizeSet α n t L)

private theorem listSizeSet_bddAbove (n t L : ℕ) :
    BddAbove (listSizeSet α n t L) := by
  refine ⟨Fintype.card α ^ n, ?_⟩
  rintro m ⟨C, hC, rfl⟩
  rw [← wordsOfLength_card α n]
  exact Finset.card_le_card fun w hw => (mem_wordsOfLength α).mpr (hC.1 w hw)

omit [Fintype α] in
private theorem listSizeSet_nonempty (n t L : ℕ) :
    (listSizeSet α n t L).Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩

theorem exists_maxDeletionListSize_code (n t L : ℕ) :
    ∃ C : Finset (List α), DeletionListDecodable C n t L ∧
      C.card = maxDeletionListSize α n t L :=
  Nat.sSup_mem (listSizeSet_nonempty α n t L) (listSizeSet_bddAbove α n t L)

theorem card_le_maxDeletionListSize {n t L : ℕ} {C : Finset (List α)}
    (hC : DeletionListDecodable C n t L) : C.card ≤ maxDeletionListSize α n t L :=
  le_csSup (listSizeSet_bddAbove α n t L) ⟨C, hC, rfl⟩

theorem maxDeletionListSize_le_alphabet_pow (n t L : ℕ) :
    maxDeletionListSize α n t L ≤ Fintype.card α ^ n := by
  obtain ⟨C, hC, hc⟩ := exists_maxDeletionListSize_code α n t L
  rw [← hc, ← wordsOfLength_card α n]
  exact Finset.card_le_card fun w hw => (mem_wordsOfLength α).mpr (hC.1 w hw)

theorem one_le_maxDeletionListSize [Nonempty α] {n t L : ℕ} (hL : 1 ≤ L) :
    1 ≤ maxDeletionListSize α n t L := by
  classical
  let C : Finset (List α) := {List.replicate n (Classical.arbitrary α)}
  have hC : DeletionListDecodable C n t L := by
    refine ⟨by simp [C], fun y _ => ?_⟩
    exact (Finset.card_filter_le _ _).trans (by simpa [C] using hL)
  simpa [C] using card_le_maxDeletionListSize α hC

/-- The exact finite prefix-shortening bound, including the alphabet-size factor. -/
theorem maxDeletionListSize_le_prefix_factor {n m t t' L : ℕ}
    (hm : m ≤ n) (ht : t ≤ m) (htt' : t' ≤ t) :
    maxDeletionListSize α n t L ≤
      Fintype.card α ^ (n - m) * maxDeletionListSize α m t' L := by
  obtain ⟨C, hC, hc⟩ := exists_maxDeletionListSize_code α n t L
  let p : List α → List α := List.take (n - m)
  let T := wordsOfLength α (n - m)
  have hp : ∀ w ∈ C, p w ∈ T := by
    intro w hw
    exact (mem_wordsOfLength α).mpr (by simp [p, hC.1 w hw])
  have hbound (a : List α) (ha : a ∈ T) :
      (C.filter fun w => p w = a).card ≤ maxDeletionListSize α m t' L := by
    let E := C.filter fun w => p w = a
    have ha' : a.length = n - m := (mem_wordsOfLength α).mp ha
    have hE : DeletionListDecodable E (a.length + m) t L := by
      have han : a.length + m = n := by omega
      rw [han]
      exact ⟨fun w hw => hC.1 w (Finset.mem_filter.mp hw).1,
        fun y hy => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hC.2 y hy)⟩
    have hprefix (w : List α) (hw : w ∈ E) : w.take a.length = a := by
      rw [ha']
      exact (Finset.mem_filter.mp hw).2
    obtain ⟨hs, hd⟩ := removeCommonPrefix E a ht htt' hE hprefix
    rw [← hs]
    exact card_le_maxDeletionListSize α hd
  rw [← hc, Finset.card_eq_sum_card_fiberwise hp, ← wordsOfLength_card α (n - m)]
  calc
    (∑ a ∈ T, (C.filter fun w => p w = a).card) ≤
        ∑ _ ∈ T, maxDeletionListSize α m t' L := Finset.sum_le_sum hbound
    _ = _ := by simp [T]

omit [Fintype α] in
/-- A common subsequence witnesses a list-decoding obstruction at the
specified budget after truncation to the exact output length. -/
theorem commonSubsequence_card_le_of_listDecodable {n t L : ℕ} {C S : Finset (List α)}
    (hC : DeletionListDecodable C n t L) (hS : S ⊆ C)
    {y : List α} (hy : n - t ≤ y.length) (hsub : ∀ w ∈ S, y.Sublist w) :
    S.card ≤ L := by
  have hlen : (y.take (n - t)).length = n - t := by simp [List.length_take, min_eq_left hy]
  refine (Finset.card_le_card ?_).trans (hC.2 _ hlen)
  exact fun w hw => Finset.mem_filter.mpr ⟨hS hw, (List.take_sublist _ _).trans (hsub w hw)⟩

/-- Integer rounding at the closed deletion threshold. -/
theorem nat_sub_floor_le_of_common_length {n k : ℕ} {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hk : (1 - δ) * n ≤ (k : ℝ)) :
    n - ⌊δ * (n : ℝ)⌋₊ ≤ k := by
  have hf : ⌊δ * (n : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hδ₁)
  by_contra! h
  have hnat : k + ⌊δ * (n : ℝ)⌋₊ + 1 ≤ n := by omega
  have hnat' : (k : ℝ) + (⌊δ * (n : ℝ)⌋₊ : ℕ) + 1 ≤ n := by exact_mod_cast hnat
  linarith only [hk, hnat', Nat.lt_floor_add_one (δ * (n : ℝ))]

/-- Threshold transfer at a fixed block length, including equality at the
threshold whenever the common-subsequence assertion holds there. -/
theorem maxDeletionListSize_le_of_commonSubsequence {n L : ℕ} {δ B : ℝ}
    (hδ₁ : δ ≤ 1)
    (hLCS : ∀ C : Finset (List α), (∀ w ∈ C, w.length = n) → B < (C.card : ℝ) →
      ∃ S : Finset (List α), S ⊆ C ∧ L < S.card ∧
        ∃ y : List α, (1 - δ) * n ≤ (y.length : ℝ) ∧ ∀ w ∈ S, y.Sublist w) :
    (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L : ℝ) ≤ B := by
  obtain ⟨C, hC, hc⟩ := exists_maxDeletionListSize_code α n ⌊δ * (n : ℝ)⌋₊ L
  rw [← hc]
  by_contra! h
  obtain ⟨S, hS, hSc, y, hy, hsub⟩ := hLCS C hC.1 h
  exact not_lt.mpr
    (commonSubsequence_card_le_of_listDecodable α hC hS
      (nat_sub_floor_le_of_common_length hδ₁ hy) hsub) hSc

/-- The normalized block rate at the sharp integer deletion budget. -/
noncomputable def deletionListBlockRate (L : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  log2 (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L) / n

/-- The asymptotic rate is the limsup, expressed as the infimum of eventual
upper bounds, as in the repository definition of binary deletion capacity. -/
noncomputable def deletionListRate (L : ℕ) (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ r}

private theorem deletionListBlockRate_nonneg [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    (δ : ℝ) (n : ℕ) : 0 ≤ deletionListBlockRate α L δ n := by
  have h : (1 : ℝ) ≤ maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L := by
    exact_mod_cast one_le_maxDeletionListSize α hL
  unfold deletionListBlockRate log2
  exact div_nonneg (div_nonneg (Real.log_nonneg h) (Real.log_nonneg one_le_two)) (Nat.cast_nonneg n)

private theorem deletionListRate_terms_bddBelow [Nonempty α] {L : ℕ} (hL : 1 ≤ L) (δ : ℝ) :
    BddBelow {r : ℝ | ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ r} :=
  ⟨0, fun r hr => by
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ r from hr).exists
    exact (deletionListBlockRate_nonneg α hL δ n).trans hn⟩

private theorem log2_mono_on_positive {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg one_le_two)

private theorem log2_mul_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem log2_pow_eq (x : ℝ) (n : ℕ) : log2 (x^n) = n * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

theorem deletionListBlockRate_le_alphabet [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    (δ : ℝ) (n : ℕ) : deletionListBlockRate α L δ n ≤ log2 (Fintype.card α) := by
  have hq : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases hn : n = 0
  · simpa [hn, deletionListBlockRate, log2] using
      div_nonneg (Real.log_nonneg hq) (Real.log_nonneg one_le_two)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hM : (0 : ℝ) < maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L := by
    exact_mod_cast one_le_maxDeletionListSize α hL
  have hle : (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L : ℝ) ≤ (Fintype.card α : ℝ)^n := by
    exact_mod_cast maxDeletionListSize_le_alphabet_pow α n ⌊δ * (n : ℝ)⌋₊ L
  have hlog := log2_mono_on_positive hM hle
  rw [log2_pow_eq, mul_comm (n : ℝ)] at hlog
  exact (div_le_iff₀ hnp).mpr hlog

/-- The natural floor of a nonnegative linear scaling, divided by blocklength,
converges to the scaling constant. -/
private theorem floor_mul_div_tendsto (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Tendsto (fun n : ℕ => (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 ρ) := by
  have ht := (tendsto_const_nhds (x := ρ)).sub
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at ht
  have hupper : ∀ᶠ n : ℕ in atTop, (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n ≤ ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))
  have hlower : ∀ᶠ n : ℕ in atTop, ρ - (n : ℝ)⁻¹ ≤ (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), sub_mul, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne']
    linarith only [Nat.lt_floor_add_one (ρ * (n : ℝ))]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds hlower hupper

/-- Prefix shortening against a suffix rate of zero. -/
theorem deletionListRate_le_prefix [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδε : δ ≤ δ') (hδ' : δ' ≤ 1)
    (hzero : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, deletionListBlockRate α L δ' m ≤ η) :
    deletionListRate α L δ ≤ (1 - δ / δ') * log2 (Fintype.card α) := by
  let ρ := δ / δ'
  let m (n : ℕ) := ⌊ρ * (n : ℝ)⌋₊
  let ℓ := log2 (Fintype.card α)
  let R := (1 - ρ) * ℓ
  have hδ'p : 0 < δ' := hδ.trans_le hδε
  have hρ : 0 < ρ := div_pos hδ hδ'p
  have hρ₁ : ρ ≤ 1 := (div_le_one₀ hδ'p).mpr hδε
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hρ tendsto_natCast_atTop_atTop)
  have hpref : Tendsto (fun n : ℕ => (1 - (m n : ℝ) / n) * ℓ) atTop (𝓝 R) :=
    (tendsto_const_nhds.sub (floor_mul_div_tendsto ρ hρ.le)).mul_const _
  apply le_of_forall_pos_le_add
  intro η hη
  apply csInf_le (deletionListRate_terms_bddBelow α hL δ)
  change ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ R + η
  filter_upwards [hm.eventually (hzero (η / 2) (by positivity)), eventually_gt_atTop (0 : ℕ),
    hm.eventually (eventually_gt_atTop (0 : ℕ)),
    hpref.eventually (gt_mem_nhds (show R < R + η / 2 by linarith))] with n hrate hn hmp hp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m n := Nat.cast_pos.mpr hmp
  have hmn : m n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hρ₁)
  have hreal : δ' * (m n : ℝ) ≤ δ * (n : ℝ) := by
    have hf : (m n : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
    calc
      _ ≤ δ' * (ρ * n) := mul_le_mul_of_nonneg_left hf hδ'p.le
      _ = _ := by dsimp [ρ]; field_simp
  have hρδ : δ ≤ ρ := (le_div_iff₀ hδ'p).mpr
    (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')])
  have ht : ⌊δ * (n : ℝ)⌋₊ ≤ m n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hρδ (Nat.cast_nonneg n))
  have hmax := maxDeletionListSize_le_prefix_factor α hmn ht (Nat.floor_mono hreal)
    (L := L)
  have hpos (k t : ℕ) : (0 : ℝ) < maxDeletionListSize α k t L := by
    exact_mod_cast one_le_maxDeletionListSize α hL
  have hq : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hraw : log2 (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L) ≤
      (n - m n : ℕ) * ℓ + log2 (maxDeletionListSize α (m n) ⌊δ' * (m n : ℝ)⌋₊ L) := by
    have hh := log2_mono_on_positive (hpos n _) (by exact_mod_cast hmax :
      (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L : ℝ) ≤
        (Fintype.card α : ℝ) ^ (n - m n) * maxDeletionListSize α (m n) ⌊δ' * (m n : ℝ)⌋₊ L)
    rw [log2_mul_of_pos (pow_pos hq _) (hpos _ _), log2_pow_eq] at hh
    exact hh
  change log2 (maxDeletionListSize α (m n) ⌊δ' * (m n : ℝ)⌋₊ L) / m n ≤ η / 2 at hrate
  have hrate' := (div_le_iff₀ hmR).mp hrate
  rw [Nat.cast_sub hmn] at hraw
  have hsmall : (η / 2) * (m n : ℝ) ≤ (η / 2) * n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by positivity)
  have hh := hraw.trans (add_le_add_right (hrate'.trans hsmall) _)
  unfold deletionListBlockRate
  rw [div_le_iff₀ hnR]
  have hpn : ((n : ℝ) - m n) * ℓ < (R + η / 2) * n := by
    calc
      _ = ((1 - (m n : ℝ) / n) * ℓ) * n := by field_simp
      _ < _ := mul_lt_mul_of_pos_right hp hnR
  nlinarith only [hh, hpn]

/-- Corollary 1's shortening conclusion on the full interval. Its premise is
exactly the vanishing suffix-rate estimate above the positive threshold. -/
theorem deletionListRate_le_threshold_line [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    {δ θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ)
    (hzero : ∀ δ' ∈ Set.Ioo θ 1, ∀ η : ℝ, 0 < η →
      ∀ᶠ m in atTop, deletionListBlockRate α L δ' m ≤ η) :
    deletionListRate α L δ ≤ (1 - δ / θ) * log2 (Fintype.card α) := by
  by_cases hδ₀ : δ = 0
  · simp only [hδ₀, zero_div, sub_zero, one_mul]
    exact csInf_le (deletionListRate_terms_bddBelow α hL 0)
      (Eventually.of_forall fun n => deletionListBlockRate_le_alphabet α hL 0 n)
  have hcont : ContinuousAt (fun δ' : ℝ =>
      (1 - δ / δ') * log2 (Fintype.card α)) θ := by
    apply ContinuousAt.mul_const
    exact continuousAt_const.sub (continuousAt_const.div continuousAt_id hθ.ne')
  have hlim := hcont.continuousWithinAt (s := Set.Ioi θ)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hθ₁] with δ' hd'
  exact deletionListRate_le_prefix α hL (lt_of_le_of_ne hδ (Ne.symm hδ₀))
    (hδθ.trans hd'.1.le) hd'.2.le (hzero δ' hd')

private theorem log2_two_rpow (x : ℝ) : log2 ((2 : ℝ)^x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num)]
  field_simp [(Real.log_pos one_lt_two).ne']

private theorem log2_rpow_div_tendsto (A : ℝ) :
    Tendsto (fun n : ℕ => log2 (n : ℝ) ^ A / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ A / n) atTop (𝓝 0) := by
    have hreal := (isLittleO_log_rpow_rpow_atTop (s := 1) A zero_lt_one).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one] using
      hreal.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hscaled := h.div_const ((Real.log 2)^A)
  simp only [zero_div] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  unfold log2
  rw [Real.div_rpow (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg one_le_two),
    div_right_comm]

/-- A quasipolynomial bound on the actual optimal code size implies zero rate. -/
theorem zeroDeletionListRate_of_quasipolynomial [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    (δ A : ℝ)
    (hbound : ∀ᶠ n in atTop,
      (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L : ℝ) ≤ 2 ^ (log2 (n : ℝ)^A)) :
    deletionListRate α L δ = 0 ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ η := by
  have hvan (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ η := by
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ),
      (log2_rpow_div_tendsto A).eventually (gt_mem_nhds hη)] with n hb hn ht
    have hm : (0 : ℝ) < maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L := by
      exact_mod_cast one_le_maxDeletionListSize α hL
    have hlog := log2_mono_on_positive hm hb
    rw [log2_two_rpow] at hlog
    exact (div_le_div_of_nonneg_right hlog (Nat.cast_pos.mpr hn).le).trans (le_of_lt ht)
  refine ⟨le_antisymm ?_ ?_, hvan⟩
  · apply le_of_forall_pos_le_add
    intro η hη
    rw [zero_add]
    unfold deletionListRate
    exact csInf_le (deletionListRate_terms_bddBelow α hL δ) (hvan η hη)
  · apply le_csInf
    · exact ⟨_, hvan 1 zero_lt_one⟩
    · intro r hr
      obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, deletionListBlockRate α L δ n ≤ r from hr).exists
      exact (deletionListBlockRate_nonneg α hL δ n).trans hn

/-- A quasipolynomial common-subsequence theorem at deletion fraction `θ`
transfers to actual list codes at every larger deletion fraction, including
the endpoint. The common-subsequence assertion remains an explicit premise. -/
theorem commonSubsequence_zeroRate_consequence [Nonempty α] {L : ℕ} (hL : 1 ≤ L)
    {θ δ A : ℝ} (hθδ : θ ≤ δ) (hδ : δ ≤ 1)
    (hLCS : ∀ᶠ n : ℕ in atTop,
      ∀ C : Finset (List α), (∀ w ∈ C, w.length = n) →
        2 ^ (log2 (n : ℝ)^A) < (C.card : ℝ) →
        ∃ S : Finset (List α), S ⊆ C ∧ L < S.card ∧
          ∃ y : List α, (1 - θ) * n ≤ (y.length : ℝ) ∧ ∀ w ∈ S, y.Sublist w) :
    (∀ᶠ n in atTop,
      (maxDeletionListSize α n ⌊δ * (n : ℝ)⌋₊ L : ℝ) ≤ 2 ^ (log2 (n : ℝ)^A)) ∧
    deletionListRate α L δ = 0 := by
  have he := hLCS.mono fun n hn => maxDeletionListSize_le_of_commonSubsequence α hδ
    fun C hlen hc => by
      obtain ⟨S, hS, hSc, y, hy, hs⟩ := hn C hlen hc
      have hle := mul_le_mul_of_nonneg_right (sub_le_sub_left hθδ 1) (Nat.cast_nonneg n)
      exact ⟨S, hS, hSc, y, hle.trans hy, hs⟩
  exact ⟨he, (zeroDeletionListRate_of_quasipolynomial α hL δ A he).1⟩

/-- The supremum of deletion fractions admitting positive asymptotic rate. -/
noncomputable def deletionListThreshold (L : ℕ) : ℝ :=
  sSup {δ ∈ Set.Icc (0 : ℝ) 1 | 0 < deletionListRate α L δ}

theorem deletionListThreshold_le_of_zero_above {L : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hzero : ∀ δ ∈ Set.Ioc θ 1, deletionListRate α L δ = 0) :
    deletionListThreshold α L ≤ θ := by
  unfold deletionListThreshold
  let S := {δ ∈ Set.Icc (0 : ℝ) 1 | 0 < deletionListRate α L δ}
  change sSup S ≤ θ
  by_cases hS : S.Nonempty
  · exact csSup_le hS fun δ hδ => by
      by_contra! h
      exact ((hzero δ ⟨h, hδ.1.2⟩) ▸ hδ.2).false
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact hθ

/-- The exact content of the pair common-subsequence bound, stated with
a common subsequence and its length to avoid a redundant maximization. -/
def PairCommonSubsequenceBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ C : Finset (List Bool), (∀ w ∈ C, w.length = n) →
      2 ^ (log2 (n : ℝ)^A) < (C.card : ℝ) →
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ w : List Bool,
        ((1 + pairGain) / 2 - ε) * n ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y

/-- The unique-decoding part of Theorem 3 follows from the still-open Lean
premise `PairCommonSubsequenceBound`. This theorem verifies the operational
reduction and the exact decimal cutoff. -/
theorem binaryPair_operationalConsequence (hPair : PairCommonSubsequenceBound) :
    (∀ δ ∈ Set.Ioc ((1 - pairGain) / 2) 1,
      ∃ A : ℝ, (∀ᶠ n in atTop,
        (maxDeletionListSize Bool n ⌊δ * (n : ℝ)⌋₊ 1 : ℝ) ≤ 2 ^ (log2 (n : ℝ)^A)) ∧
        deletionListRate Bool 1 δ = 0) ∧
    deletionListThreshold Bool 1 ≤ (165 + 4 * Real.sqrt 5) / 356 ∧
    deletionListThreshold Bool 1 < 0.488608 := by
  let θ := (1 - pairGain) / 2
  have hθ : 0 < θ := by
    change 0 < (1 - pairGain) / 2
    rw [pairCutoffBounds.1]
    positivity
  have hrate (δ : ℝ) (hδ : δ ∈ Set.Ioc θ 1) :
      ∃ A : ℝ, (∀ᶠ n in atTop,
        (maxDeletionListSize Bool n ⌊δ * (n : ℝ)⌋₊ 1 : ℝ) ≤ 2 ^ (log2 (n : ℝ)^A)) ∧
        deletionListRate Bool 1 δ = 0 := by
    let ε := (δ - θ) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hδ.1) (by norm_num)
    have he : θ + ε ≤ δ := by dsimp [ε]; linarith [hδ.1]
    obtain ⟨A, hA⟩ := hPair ε hε
    refine ⟨A, commonSubsequence_zeroRate_consequence Bool (by norm_num) he hδ.2 ?_⟩
    filter_upwards [hA] with n hn C hl hc
    obtain ⟨x, hx, y, hy, hxy, w, hw, hwx, hwy⟩ := hn C hl hc
    have hlen : (1 - (θ + ε)) * (n : ℝ) = ((1 + pairGain) / 2 - ε) * n := by
      dsimp [θ]
      ring
    refine ⟨{x, y}, ?_, by simp [hxy], w, hlen.le.trans hw, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hθbound := deletionListThreshold_le_of_zero_above Bool hθ.le (L := 1)
    fun δ hδ => (hrate δ hδ).choose_spec.2
  have hnum := hθbound.trans_eq pairCutoffBounds.1
  exact ⟨hrate, hnum, hnum.trans_lt pairCutoffBounds.2.1⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
