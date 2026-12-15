import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSignatureCount
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The size and width thresholds in the single-ended signature argument. -/
open Filter
open scoped Classical Topology
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

variable {m η : ℝ}

/-- Absorb any fixed class size by raising the real exponent in Lemma 4 by one. -/
theorem class_budget {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^((Real.logb 2 n)^A) * K ≤
      (2:ℝ)^((Real.logb 2 n)^(A+1)) := by
  have ht : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 (Real.logb 2 K + 1))] with n hn
  let L := Real.logb 2 n
  have hL : 1 ≤ L := (le_max_left _ _).trans hn
  have hL' : Real.logb 2 K + 1 ≤ L := (le_max_right _ _).trans hn
  have hh := le_mul_of_one_le_left (sub_nonneg.mpr hL) (Real.one_le_rpow hL hA)
  have he : (K:ℝ) = (2:ℝ)^Real.logb 2 K :=
    (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hK)).symm
  change (2:ℝ)^(L^A)*K ≤ (2:ℝ)^(L^(A+1))
  rw [he,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.rpow_add (zero_lt_one.trans_le hL),Real.rpow_one]
  linarith only [hh,hL']

theorem signature_class (a₀ : ℕ) (hm : 0 < m) (hη : 0 < η) (k : ℝ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Finset (List Bool)) (sg : List Bool → Signature),
      (∀ x ∈ C, Recorded n a₀ m η k (sg x)) →
      (2:ℝ)^((Real.logb 2 n)^(2 + depthExponent a₀ m η + 1)) < (C.card:ℝ) →
      ∃ s ∈ C.image sg, K < (C.filter fun x => sg x = s).card := by
  have hA : 0 ≤ 2 + depthExponent a₀ m η := by unfold depthExponent; positivity
  filter_upwards [recorded_signature_count a₀ hm hη k,
    class_budget hA (Nat.succ_pos K)] with n hn hbudget C sg hsg hsize
  have hc := hn (C.image sg) (by
    rintro s hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    exact hsg x hx)
  have hcard : ((C.image sg).card : ℝ) * (K+1:ℕ) < C.card :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (K+1))).trans hbudget) hsize
  have hh : (C.image sg).card * (K+1) < C.card := by exact_mod_cast hcard
  obtain ⟨r,hr,h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x hx => Finset.mem_image_of_mem sg hx) hh
  exact ⟨r,hr,h.le⟩

/-- A fixed multiple of the depth envelope is eventually below half
the word length. This holds for the real exponent, without rounding it. -/
theorem slots_small (D C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (2 + Real.logb 2 (2*n))^D < (n:ℝ)/2 := by
  let c := (Real.log 2)^D / (32*C)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun n : ℕ => 8*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop D (show (0:ℝ) < 1 by norm_num)).bound hc
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  have hlog : 0 ≤ Real.log (8*n) := Real.log_nonneg (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn'
    linarith)
  have he : 2 + Real.logb 2 (2*n) = Real.log (8*n) / Real.log 2 := by
    have he' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
    rw [show (8:ℝ)*n = 4*(2*n) by ring,Real.log_mul (by norm_num) (by positivity),
      he',Real.logb]
    field_simp
  change ‖Real.log (8*n)^D‖ ≤ c * ‖(8*(n:ℝ))^(1:ℝ)‖ at hn
  rw [Real.rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn
  rw [he,Real.div_rpow hlog hl.le]
  calc
    _ ≤ C * ((c * (8*n)) / (Real.log 2)^D) := by gcongr
    _ = (n:ℝ)/4 := by unfold c; field_simp; ring
    _ < _ := by linarith

theorem depth_small (a₀ : ℕ) (hm : 0 < m) (hη : 0 < η) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, n ≤ 2*P → P ≤ 2*n →
      2^depthLimit a₀ m η P * L < P := by
  let C := (2:ℝ)^⌈Real.logb 2 (2/η)⌉₊
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [slots_small (depthExponent a₀ m η) (((L:ℝ)+1)*C) (by positivity),
    eventually_ge_atTop (1:ℕ)] with n hn hn' P hP hp
  have hs := depth_slots (a₀:=a₀) hm hη (show 1 ≤ P by omega) hp
  have he : (n:ℝ) / 2 ≤ P := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact_mod_cast hP
  have hh : (2:ℝ)^depthLimit a₀ m η P * L < P := calc
    _ ≤ ((L:ℝ)+1) * ((2:ℝ)^depthLimit a₀ m η P) := by
      rw [mul_comm]; gcongr; linarith
    _ ≤ ((L:ℝ)+1)*C*(2+Real.logb 2 (2*n))^depthExponent a₀ m η := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ < _ := hn.trans_le he
  exact_mod_cast hh

/-- Uniform in the padding and in the regular depth selected by the word.
Consequently any fixed lower bound required by the finite gain theorem
is available on the entire signature class. -/
theorem width_large (a₀ : ℕ) (hm : 0 < m) (hη : 0 < η) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P d B : ℕ, n ≤ 2*P → P ≤ 2*n →
      d ≤ depthLimit a₀ m η P → P = 2^d * B → L < B := by
  filter_upwards [depth_small a₀ hm hη L] with n hn P d B hP hp hd he
  by_contra! h
  have hle : P ≤ 2^depthLimit a₀ m η P * L := by
    calc
      _ = 2^d * B := he
      _ ≤ _ := by gcongr
  exact (hn P hP hp).not_ge hle

theorem dyadic_room (a₀ : ℕ) (hm : 0 < m) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, n ≤ 2*2^T → 2^T ≤ 2*n →
      depthLimit a₀ m η (2^T) + a₀ ≤ T := by
  filter_upwards [depth_small a₀ hm hη (2^a₀)] with n hn T hT hT'
  have h := hn (2^T) hT hT'
  rw [← pow_add] at h
  exact le_of_lt ((pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

/-- Exact dyadic fine-cell width for the shared partition. -/
theorem fine_width {d : ℕ} (hη : 0 < η) (hη' : η < 1) (hlarge : 1 ≤ η^2*2^d) :
    let f := 2^⌊Real.logb 2 (η^2*2^d)⌋₊
    0 < (f:ℕ) ∧ f ∣ 2^d ∧ (f:ℝ) ≤ η^2*2^d ∧ η^2*2^d < 2*(f:ℝ) := by
  let x := η^2*2^d
  let l := ⌊Real.logb 2 x⌋₊
  have hx : 0 < x := zero_lt_one.trans_le hlarge
  have hlog : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hlarge
  have hpow := Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hx
  have hl : (2:ℝ)^l ≤ x := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.floor_le hlog)).trans_eq hpow
  have hu : x < 2*(2:ℝ)^l := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (Nat.lt_floor_add_one (Real.logb 2 x))
    rw [hpow,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,Real.rpow_natCast,mul_comm] at h
    exact h
  have hd : l ≤ d := by
    have hle : x ≤ (2:ℝ)^d := mul_le_of_le_one_left (by positivity) (by nlinarith)
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hl.trans hle)
  change 0 < (2:ℕ)^l ∧ 2^l ∣ (2:ℕ)^d ∧ (Nat.cast (2^l) : ℝ) ≤ x ∧ x < 2*(Nat.cast (2^l) : ℝ)
  push_cast
  exact ⟨by positivity,pow_dvd_pow 2 hd,hl,hu⟩

run_cmd do
  for result in #[``class_budget, ``signature_class, ``slots_small, ``depth_small, ``width_large, ``dyadic_room, ``fine_width] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
