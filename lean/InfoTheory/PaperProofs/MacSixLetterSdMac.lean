import InfoTheory.PaperProofs.MacMaxErrorFiniteCodes

/-!
# Finite zero-error certificates for the six-letter regular semi-noisy deterministic MAC

The Ahlswede–Cai six-letter regular sd-MAC: data input `x ∈ {0,…,5}`, controller `s ∈ {0,1}`.
State `0` reveals the block of `x` in `{012|345}`, state `1` reveals the block of `x` in
`{01|23|45}`; the controller is always revealed. Output alphabet `Fin 5`:
`y = [x ≥ 3]` for `s = 0` and `y = 2 + ⌊x/2⌋` for `s = 1`.

All statements are about the frozen objects `IsMacMaxErrorAchievable` and
`macMaxErrorRayCapacity` of `InfoTheory.Problems.MacDeterministicMaximalErrorCapacity`,
applied to the rational instance `sixMac := macOfWeights sixWeights _`.

* `six_injective₂`, `six_achievable₂`: a length-2 zero-error code with `6 × 3` messages, so every
  `(r₁, r₂)` with `2 r₁ < log₂ 6`, `2 r₂ < log₂ 3` is achievable.
* `six_injective₃a`, `six_achievable₃a`: a length-3 code with `12 × 7` messages.
* `six_injective₃b`, `six_achievable₃b`: a length-3 code with `18 × 4` messages.
* Ray lower bounds: `log₂ 6 / 10 ≤ C_ray(5,3)`, `log₂ 12 / 12 ≤ C_ray(4,3)`, `2/3 ≤ C_ray(2,1)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MacSixLetterSdMac

open InfoTheory InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
open InfoTheory.PaperProofs.MacMaxErrorFiniteCodes

/-- Deterministic output map of the six-letter sd-MAC. -/
def sixOut (x : Fin 6 × Fin 2) : Fin 5 :=
  if x.2 = 0 then (if x.1.val < 3 then 0 else 1)
  else ⟨2 + x.1.val / 2, by have := x.1.isLt; omega⟩

/-- Integer weights: `1` on the output letter, `0` elsewhere. -/
def sixWeights : Fin 6 → Fin 2 → Fin 5 → ℕ :=
  fun a b y => if y = sixOut (a, b) then 1 else 0

lemma sixWeights_pos : ∀ x₁ x₂, 0 < ∑ y, sixWeights x₁ x₂ y := by decide

/-- The six-letter regular sd-MAC as a rational instance of the frozen statement. -/
noncomputable def sixMac : DMC (Fin 6 × Fin 2) (Fin 5) := macOfWeights sixWeights sixWeights_pos

lemma six_trans_eq_zero (x : Fin 6 × Fin 2) (y : Fin 5) (hy : y ≠ sixOut x) :
    sixMac.trans x y = 0 := by
  have hv : sixWeights x.1 x.2 y = 0 := by
    unfold sixWeights
    split_ifs with h
    · exact absurd h hy
    · rfl
  change ((sixWeights x.1 x.2 y : ℕ) : ℝ) / _ = 0
  rw [hv]
  simp

/-! ### Length 2: `6 × 3` (letters `A,B,C,D = 0,2,3,4`) -/

/-- User 1: `AB, AD, BA, CC, DA, DD`. -/
def enc₁₂ : Fin 6 → Fin 2 → Fin 6 :=
  ![![0, 2], ![0, 4], ![2, 0], ![3, 3], ![4, 0], ![4, 4]]

/-- User 2: every state pair except `00`. -/
def enc₂₂ : Fin 3 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0], ![1, 1]]

theorem six_injective₂ :
    Function.Injective fun p : Fin 6 × Fin 3 => fun i => sixOut (enc₁₂ p.1 i, enc₂₂ p.2 i) := by
  decide +kernel

/-! ### Length 3: `12 × 7` and `18 × 4` -/

/-- User 1: `AAA ABD ACB ADD BAC BDA CBA CCC DAB DAD DDA DDD`. -/
def enc₁₃a : Fin 12 → Fin 3 → Fin 6 :=
  ![![0, 0, 0], ![0, 2, 4], ![0, 3, 2], ![0, 4, 4], ![2, 0, 3], ![2, 4, 0],
    ![3, 2, 0], ![3, 3, 3], ![4, 0, 2], ![4, 0, 4], ![4, 4, 0], ![4, 4, 4]]

/-- User 2: every state triple except `000`. -/
def enc₂₃a : Fin 7 → Fin 3 → Fin 2 :=
  ![![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

theorem six_injective₃a :
    Function.Injective fun p : Fin 12 × Fin 7 => fun i => sixOut (enc₁₃a p.1 i, enc₂₃a p.2 i) := by
  decide +kernel

/-- User 1: `AAA AAD ABB ACD ADA ADC BAB BBA BDD CAD CCC CDA DAA DAC DBD DCA DDB DDD`. -/
def enc₁₃b : Fin 18 → Fin 3 → Fin 6 :=
  ![![0, 0, 0], ![0, 0, 4], ![0, 2, 2], ![0, 3, 4], ![0, 4, 0], ![0, 4, 3],
    ![2, 0, 2], ![2, 2, 0], ![2, 4, 4], ![3, 0, 4], ![3, 3, 3], ![3, 4, 0],
    ![4, 0, 0], ![4, 0, 3], ![4, 2, 4], ![4, 3, 0], ![4, 4, 2], ![4, 4, 4]]

/-- User 2: the state triples of weight at least two. -/
def enc₂₃b : Fin 4 → Fin 3 → Fin 2 :=
  ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

theorem six_injective₃b :
    Function.Injective fun p : Fin 18 × Fin 4 => fun i => sixOut (enc₁₃b p.1 i, enc₂₃b p.2 i) := by
  decide +kernel

/-! ### Frozen-sense achievability -/

theorem six_achievable₂ {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hl₁ : 2 * r₁ < Real.logb 2 6) (hl₂ : 2 * r₂ < Real.logb 2 3) :
    IsMacMaxErrorAchievable sixMac r₁ r₂ := by
  obtain ⟨dec, hdec⟩ := exists_dec_zero_of_injective sixMac sixOut six_trans_eq_zero
    enc₁₂ enc₂₂ six_injective₂
  refine isMacMaxErrorAchievable_of_zeroError sixMac (n₀ := 2) (by norm_num)
    enc₁₂ enc₂₂ dec hdec h₁ h₂ (Or.inr ?_) (Or.inr ?_)
  · simpa using hl₁
  · simpa using hl₂

theorem six_achievable₃a {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hl₁ : 3 * r₁ < Real.logb 2 12) (hl₂ : 3 * r₂ < Real.logb 2 7) :
    IsMacMaxErrorAchievable sixMac r₁ r₂ := by
  obtain ⟨dec, hdec⟩ := exists_dec_zero_of_injective sixMac sixOut six_trans_eq_zero
    enc₁₃a enc₂₃a six_injective₃a
  refine isMacMaxErrorAchievable_of_zeroError sixMac (n₀ := 3) (by norm_num)
    enc₁₃a enc₂₃a dec hdec h₁ h₂ (Or.inr ?_) (Or.inr ?_)
  · simpa using hl₁
  · simpa using hl₂

theorem six_achievable₃b {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hl₁ : 3 * r₁ < Real.logb 2 18) (hl₂ : 3 * r₂ < Real.logb 2 4) :
    IsMacMaxErrorAchievable sixMac r₁ r₂ := by
  obtain ⟨dec, hdec⟩ := exists_dec_zero_of_injective sixMac sixOut six_trans_eq_zero
    enc₁₃b enc₂₃b six_injective₃b
  refine isMacMaxErrorAchievable_of_zeroError sixMac (n₀ := 3) (by norm_num)
    enc₁₃b enc₂₃b dec hdec h₁ h₂ (Or.inr ?_) (Or.inr ?_)
  · simpa using hl₁
  · simpa using hl₂

/-! ### Ray lower bounds -/

/-- Generic sup argument: if every `t ∈ [0, c)` is achievable on the ray, then `c ≤ C_ray`. -/
theorem le_ray_of_forall_lt {α β c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β)
    (hc : 0 ≤ c)
    (hach : ∀ t, 0 ≤ t → t < c → IsMacMaxErrorAchievable sixMac (t * α) (t * β)) :
    c ≤ macMaxErrorRayCapacity sixMac α β := by
  have hnn : 0 ≤ macMaxErrorRayCapacity sixMac α β :=
    InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg
      sixMac hα hβ hsum
  by_contra hcon
  push Not at hcon
  set t := (macMaxErrorRayCapacity sixMac α β + c) / 2
  have ht0 : 0 ≤ t := by positivity
  have htc : t < c := by simp only [t]; linarith
  have hle := le_macMaxErrorRayCapacity_of_achievable sixMac hα hβ hsum ht0 (hach t ht0 htc)
  simp only [t] at hle
  linarith

lemma logb_six_pos : 0 < Real.logb 2 (6 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
lemma logb_twelve_pos : 0 < Real.logb 2 (12 : ℝ) := Real.logb_pos one_lt_two (by norm_num)

/-- `6^{3/5} ≤ 3`, i.e. `(3/5) log₂ 6 ≤ log₂ 3` (from `6³ = 216 ≤ 243 = 3⁵`). -/
lemma logb_six_le : 3 * Real.logb 2 (6 : ℝ) ≤ 5 * Real.logb 2 3 := by
  have h1 : 3 * Real.logb 2 (6 : ℝ) = Real.logb 2 (6 ^ 3) := by
    rw [Real.logb_pow]; norm_num
  have h2 : 5 * Real.logb 2 (3 : ℝ) = Real.logb 2 (3 ^ 5) := by
    rw [Real.logb_pow]; norm_num
  rw [h1, h2]
  exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)

/-- `12^{3/4} ≤ 7`, i.e. `3 log₂ 12 ≤ 4 log₂ 7` (from `12³ = 1728 ≤ 2401 = 7⁴`). -/
lemma logb_twelve_le : 3 * Real.logb 2 (12 : ℝ) ≤ 4 * Real.logb 2 7 := by
  have h1 : 3 * Real.logb 2 (12 : ℝ) = Real.logb 2 (12 ^ 3) := by
    rw [Real.logb_pow]; norm_num
  have h2 : 4 * Real.logb 2 (7 : ℝ) = Real.logb 2 (7 ^ 4) := by
    rw [Real.logb_pow]; norm_num
  rw [h1, h2]
  exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)

lemma logb_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp

lemma logb_eighteen_gt : 4 < Real.logb 2 (18 : ℝ) := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
  norm_num

/-- `log₂ 6 / 10 ≤ C_ray(sixMac; 5, 3)` (≈ 0.25850). -/
theorem six_ray_five_three : Real.logb 2 6 / 10 ≤ macMaxErrorRayCapacity sixMac 5 3 := by
  refine le_ray_of_forall_lt (by norm_num) (by norm_num) (by norm_num)
    (by have := logb_six_pos; positivity) fun t ht htc => ?_
  have := logb_six_le
  exact six_achievable₂ (by positivity) (by positivity) (by nlinarith) (by nlinarith)

/-- `log₂ 12 / 12 ≤ C_ray(sixMac; 4, 3)` (≈ 0.29875). -/
theorem six_ray_four_three : Real.logb 2 12 / 12 ≤ macMaxErrorRayCapacity sixMac 4 3 := by
  refine le_ray_of_forall_lt (by norm_num) (by norm_num) (by norm_num)
    (by have := logb_twelve_pos; positivity) fun t ht htc => ?_
  have := logb_twelve_le
  exact six_achievable₃a (by positivity) (by positivity) (by nlinarith) (by nlinarith)

/-- `2/3 ≤ C_ray(sixMac; 2, 1)`. -/
theorem six_ray_two_one : (2 : ℝ) / 3 ≤ macMaxErrorRayCapacity sixMac 2 1 := by
  refine le_ray_of_forall_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t ht htc => ?_
  have := logb_eighteen_gt
  exact six_achievable₃b (by positivity) (by positivity) (by nlinarith)
    (by rw [logb_four]; nlinarith)

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_injective₂,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_injective₃a,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_injective₃b,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_achievable₂,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_achievable₃a,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_achievable₃b,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_ray_five_three,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_ray_four_three,
      ``InfoTheory.PaperProofs.MacSixLetterSdMac.six_ray_two_one] do
    let axioms ← Lean.collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacSixLetterSdMac
