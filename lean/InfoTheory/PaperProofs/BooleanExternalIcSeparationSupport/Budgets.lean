import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The exact scalar budgets in the Boolean search-to-prediction reduction. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

def bitBudget (k : ℕ) : ℕ := 2^k / (32*k)
def sliceBudget (k : ℕ) : ℕ := bitBudget k + 16
def hashBudget (k : ℕ) : ℕ := (4*k+2)*sliceBudget k

theorem scalar_small_error (B H : ℕ) (hB : 16 ≤ B) (hH : 4*B ≤ H) :
    (1/63 : ℝ) + 2*Real.sqrt B * ((2 : ℝ)^H)⁻¹ < 1/16 ∧
      (15/32 : ℝ)*(1-3/256-1/4) > 1/3 := by
  have hBs : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hsqrt : Real.sqrt B ≤ (B : ℝ) := by
    exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hpow : (B : ℝ) ≤ (2 : ℝ)^B := by exact_mod_cast B.lt_two_pow_self.le
  have hratio : (2 : ℝ)^B / (2 : ℝ)^H ≤ 1 / (2 : ℝ)^48 := by
    have hh : B+48 ≤ H := by omega
    have hp : (2 : ℝ)^(B+48) ≤ (2 : ℝ)^H :=
      pow_le_pow_right₀ (by norm_num) hh
    rw [pow_add] at hp
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hp)
  constructor
  · rw [← div_eq_mul_inv, mul_div_assoc]
    have h := div_le_div_of_nonneg_right (hsqrt.trans hpow) (show (0 : ℝ) ≤ 2^H by positivity)
    have h2 := mul_le_mul_of_nonneg_left (h.trans hratio) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h2 ⊢
    linarith
  · norm_num

private theorem overhead_budget (k : ℕ) (hk : 16 ≤ k) : 4*(256*k+130) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hp : 1024 ≤ (2 : ℕ)^k := (by decide : (1024 : ℕ) ≤ 2^16).trans
      (Nat.pow_le_pow_right (by decide) hk)
    calc
      _ = 4*(256*k+130) + 1024 := by ring
      _ ≤ 2^k + 2^k := Nat.add_le_add ih hp
      _ = _ := by rw [pow_succ, mul_two]

theorem scalar_hash_cost (k : ℕ) (hk : 16 ≤ k) :
    sliceBudget k < 2^k ∧ bitBudget k + 4*hashBudget k + 2 ≤ 2^k := by
  let D := bitBudget k
  have hD : D*(32*k) ≤ 2^k := Nat.div_mul_le_self _ _
  have hx : 32*D ≤ 2^k := by
    calc
      _ ≤ D*(32*k) := by
        rw [mul_comm 32 D]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hD
  have hp : 1024 ≤ (2 : ℕ)^k := (by decide : (1024 : ℕ) ≤ 2^16).trans
    (Nat.pow_le_pow_right (by decide) hk)
  have hmain : 4*((16*k+9)*D) ≤ 3*2^k := by
    calc
      _ = (4*(16*k+9))*D := by ring
      _ ≤ (3*(32*k))*D := Nat.mul_le_mul_right _ (by omega)
      _ = 3*(D*(32*k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have he : bitBudget k + 4*hashBudget k + 2 = (16*k+9)*D + (256*k+130) := by
    unfold hashBudget sliceBudget D
    ring
  constructor
  · change D+16 < 2^k
    omega
  · rw [he]
    have h := overhead_budget k hk
    omega

theorem scalar_success (k : ℕ) (hk : 16 ≤ k) :
    (3 : ℝ)/(32*(sliceBudget k : ℝ)) > ((2 : ℝ)^k)⁻¹ := by
  let D := bitBudget k
  have hD : D*(32*k) ≤ 2^k := Nat.div_mul_le_self _ _
  have hx : 32*D ≤ 2^k := by
    calc
      _ ≤ D*(32*k) := by
        rw [mul_comm 32 D]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hD
  have hp : 1024 ≤ (2 : ℕ)^k := (by decide : (1024 : ℕ) ≤ 2^16).trans
    (Nat.pow_le_pow_right (by decide) hk)
  have hb : 32*sliceBudget k < 3*2^k := by
    change 32*(D+16) < 3*2^k
    omega
  rw [← one_div]
  apply (div_lt_div_iff₀ (by positivity) (by unfold sliceBudget; positivity)).mpr
  norm_num
  exact_mod_cast hb

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
