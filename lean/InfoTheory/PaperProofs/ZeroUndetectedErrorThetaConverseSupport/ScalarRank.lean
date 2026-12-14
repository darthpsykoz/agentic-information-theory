import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Tensor
import InfoTheory.Problems.ZeroUndetectedErrorCapacity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-! The fitting-matrix rank converse for strict zero-undetected-error codes. -/

open scoped BigOperators
open Filter
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]

/-- A fitting matrix has precisely the channel's nonzero transition pattern. -/
def ScalarFits (W : DMC X Y) (A : Matrix X Y F) : Prop :=
  ∀ x y, A x y ≠ 0 ↔ 0 < W.trans x y

/-- Entrywise formula for the tensor power of a rectangular matrix. -/
def scalarMatrixPower (A : Matrix X Y F) (n : ℕ) :
    Matrix (Fin n → X) (Fin n → Y) F :=
  fun x y => ∏ i, A (x i) (y i)

theorem scalarMatrixPower_rank_le (A : Matrix X Y F) (n : ℕ) :
    (scalarMatrixPower A n).rank ≤ A.rank ^ n := by
  classical
  obtain ⟨L, R, hLR⟩ := HaemersQuantumFunctionalBarrier.matrix_rank_factor A
  have hprod : scalarMatrixPower L n * scalarMatrixPower R n = scalarMatrixPower A n := by
    ext x y
    calc
      _ = ∑ k : Fin n → Fin A.rank, ∏ i, L (x i) (k i) * R (k i) (y i) := by
        simp only [Matrix.mul_apply, scalarMatrixPower, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ k, L (x i) k * R k (y i) :=
        (Fintype.prod_sum (fun (i : Fin n) (k : Fin A.rank) => L (x i) k * R k (y i))).symm
      _ = _ := by simp only [scalarMatrixPower, ← Matrix.mul_apply, hLR]
  rw [← hprod]
  exact (Matrix.rank_mul_le_right _ _).trans (by
    simpa using (scalarMatrixPower R n).rank_le_card_height)

private theorem scalarMatrixPower_fits (W : DMC X Y) {A : Matrix X Y F}
    (hA : ScalarFits W A) (n : ℕ) :
    ScalarFits (W.power n) (scalarMatrixPower A n) := by
  intro x y
  change (∏ i, A (x i) (y i)) ≠ 0 ↔ 0 < ∏ i, W.trans (x i) (y i)
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    exact Finset.prod_pos fun i hi => (hA _ _).mp (h i hi)
  · intro h i hi
    apply (hA _ _).mpr
    by_contra! hz
    have he : W.trans (x i) (y i) = 0 := le_antisymm hz (W.nonneg _ _)
    exact h.ne' (Finset.prod_eq_zero hi he)

/-- A successful output per message exhibits a full-rank diagonal submatrix. -/
theorem scalarRank_codeSize_le (W : DMC X Y) {A : Matrix X Y F}
    (hA : ScalarFits W A) {n M : ℕ} {enc : Fin M → Fin n → X}
    {dec : (Fin n → Y) → Option (Fin M)} (hc : IsZeroUndetectedErrorCode W n M enc dec)
    (he : ∀ m, zueMsgError W n M enc dec m < 1) : M ≤ A.rank ^ n := by
  classical
  have hs (m : Fin M) : ∃ y, dec y = some m ∧ 0 < (W.power n).trans (enc m) y := by
    by_contra! h
    apply (he m).ne
    calc
      zueMsgError W n M enc dec m = ∑ y, (W.power n).trans (enc m) y := by
        unfold zueMsgError
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hd : dec y = some m
        · simp [hd, le_antisymm (h y hd) ((W.power n).nonneg _ _)]
        · simp [hd]
      _ = 1 := (W.power n).sum_one _
  choose y hy using hs
  let B := scalarMatrixPower A n
  let d : Fin M → F := fun m => B (enc m) (y m)
  have hd (m) : d m ≠ 0 := (scalarMatrixPower_fits W hA n _ _).mpr (hy m).2
  have hdiag : B.submatrix enc y = Matrix.diagonal d := by
    ext m m'
    by_cases hm : m = m'
    · subst m'
      simp [d]
    · have hz : B (enc m) (y m') = 0 := by
        by_contra hn
        exact ((scalarMatrixPower_fits W hA n _ _).mp hn).ne'
          (hc m m' _ hm (hy m').1)
      simp [Matrix.diagonal_apply_ne _ hm, hz]
  have hfull : (Matrix.diagonal d).rank = M := by
    rw [Matrix.rank_diagonal]
    simpa using Fintype.card_congr
      (⟨Subtype.val, fun m => ⟨m, hd m⟩, fun _ => rfl, fun _ => rfl⟩ :
        {m // d m ≠ 0} ≃ Fin M)
  rw [← hfull, ← hdiag]
  exact (Matrix.rank_submatrix_le _ _ _).trans (scalarMatrixPower_rank_le A n)

/-- Operational zero-undetected-error capacity is at most the logarithm of a
fitting matrix's rank upper bound. -/
theorem zeroUndetectedErrorCapacity_le_log_scalarRank (W : DMC X Y) [Nonempty X]
    {A : Matrix X Y F} (hA : ScalarFits W A) {r : ℕ} (hr : 1 ≤ r)
    (hAr : A.rank ≤ r) : zeroUndetectedErrorCapacity W ≤ log2 (r : ℝ) := by
  have hzero : IsZueAchievable W 0 := by
    refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    have h : Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ) * 0))) = 1 := by simp
    rw [h]
    refine ⟨fun _ _ => Classical.arbitrary X, fun _ => some 0, ?_, fun m => ?_⟩
    · intro m m' _ hm
      exact (hm (Subsingleton.elim m m')).elim
    · have hm : m = 0 := Subsingleton.elim _ _
      simp [zueMsgError, hm, hε.le]
  refine csSup_le ⟨0, hzero⟩ fun R (hR : IsZueAchievable W R) => ?_
  by_contra! hlt
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := zero_lt_one.trans_le hr₁
  let a : ℝ := (2 : ℝ) ^ R
  have hra : (r : ℝ) < a := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hrpos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  have hb : 1 < a / (r : ℝ) := (one_lt_div hrpos).mpr hra
  obtain ⟨N, hN⟩ := hR.2 (1/2) (by norm_num)
  obtain ⟨n, hn, hbig⟩ := ((eventually_ge_atTop N).and
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop (2 : ℝ)))).exists
  have hpow : (2 : ℝ) * (r : ℝ)^n ≤ a^n := by
    rw [div_pow] at hbig
    exact (le_div_iff₀ (pow_pos hrpos n)).mp hbig
  have hpow₁ : (1 : ℝ) ≤ (r : ℝ)^n := one_le_pow₀ hr₁
  have hfloor : r^n + 1 ≤ Nat.floor ((2 : ℝ)^((n : ℝ) * R)) := by
    apply Nat.le_floor
    rw [mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    change (r : ℝ)^n + 1 ≤ a^n
    linarith
  obtain ⟨enc, dec, hc, he⟩ := hN n hn
  have hM := (scalarRank_codeSize_le W hA hc (fun m => (he m).trans_lt (by norm_num))).trans
    (Nat.pow_le_pow_left hAr n)
  exact (not_le_of_gt (Nat.lt_succ_self (r^n)))
    (hfloor.trans ((le_max_right _ _).trans hM))

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
