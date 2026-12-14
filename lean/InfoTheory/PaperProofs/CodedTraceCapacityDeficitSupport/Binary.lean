import InfoTheory.Known.Channels
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Total variation and Bhattacharyya bounds for finite binary-input channels. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open InfoTheory.Bridge
open scoped BigOperators

variable {Y : Type*} [Fintype Y]

private noncomputable def normalizedRow (F : ProbDist Y) (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) : ProbDist Y :=
  if h : 0 < ∑ y, f y then {
    pmf := fun y => f y / ∑ z, f z
    nonneg := fun y => div_nonneg (hf y) h.le
    sum_one := by rw [← Finset.sum_div, div_self h.ne'] }
  else F

private theorem sum_mul_normalizedRow (F : ProbDist Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y)
    (y : Y) : (∑ z, f z) * (normalizedRow F f hf).pmf y = f y := by
  unfold normalizedRow
  split_ifs with h
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ h.ne']
  · have hs : (∑ y, f y) = 0 :=
      le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun z _ => hf z)
    rw [hs, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hf z)).mp hs y (Finset.mem_univ y) |>.symm

private theorem tv_eq_one_sub_overlap (P Q : ProbDist Y) :
    tvDistance P Q = 1 - ∑ y, min (P.pmf y) (Q.pmf y) := by
  have h (y : Y) :
      |P.pmf y - Q.pmf y| = P.pmf y + Q.pmf y - 2 * min (P.pmf y) (Q.pmf y) := by
    rcases le_total (P.pmf y) (Q.pmf y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [tvDistance, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_one, Q.sum_one]
  ring

/-- The binary-channel total-variation bound of Lemma 1. The original
channel is obtained by postprocessing the binary erasure channel. -/
theorem binaryCapacity_le_tv (W : DMC Bool Y) :
    W.capacity ≤ tvDistance (dmcRow W false) (dmcRow W true) := by
  classical
  let m (y : Y) := min (W.trans false y) (W.trans true y)
  let ε := ∑ y, m y
  have hm (y : Y) : 0 ≤ m y := le_min (W.nonneg _ _) (W.nonneg _ _)
  have hr (b : Bool) (y : Y) : 0 ≤ W.trans b y - m y := by
    cases b
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
  have hε₀ : 0 ≤ ε := Finset.sum_nonneg fun y _ => hm y
  have hε₁ : ε ≤ 1 := (Finset.sum_le_sum fun y _ => min_le_left _ _).trans_eq (W.sum_one false)
  let E := bec ε hε₀ hε₁
  let S (o : Option Bool) : ProbDist Y :=
    match o with
    | none => normalizedRow (dmcRow W false) m hm
    | some b => normalizedRow (dmcRow W false) (fun y => W.trans b y - m y) (hr b)
  let D : DMC (Option Bool) Y := ⟨fun o y => (S o).pmf y, fun o => (S o).nonneg, fun o => (S o).sum_one⟩
  have hfactor (b : Bool) (y : Y) : ∑ o, E.trans b o * D.trans o y = W.trans b y := by
    have hc : ε * (S none).pmf y = m y := sum_mul_normalizedRow _ _ _ _
    have hd : (1 - ε) * (S (some b)).pmf y = W.trans b y - m y := by
      have h := sum_mul_normalizedRow (dmcRow W false) (fun y => W.trans b y - m y) (hr b) y
      rw [Finset.sum_sub_distrib, W.sum_one] at h
      exact h
    rw [Fintype.sum_option]
    change ε * (S none).pmf y + (∑ z : Bool, (if b = z then 1 - ε else 0) * (S (some z)).pmf y) = _
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hc, hd]
    ring
  have hTV : tvDistance (dmcRow W false) (dmcRow W true) = 1 - ε :=
    tv_eq_one_sub_overlap _ _
  unfold DMC.capacity
  apply csSup_le
  · exact ⟨_, (ProbDist.uniform : ProbDist Bool), rfl⟩
  rintro _ ⟨P, rfl⟩
  have hgarble : ((dmcLiftRight D).joint (E.joint P)).snd = W.joint P := by
    unfold ProbDist.snd
    congr 1
    funext byPair
    rcases byPair with ⟨b, y⟩
    simp only [dmcLiftRight, DMC.joint]
    rw [Fintype.sum_prod_type]
    have he (z : Bool) : ∑ o, (P.pmf z * E.trans z o) * (if z = b then D.trans o y else 0) =
        if z = b then P.pmf z * W.trans z y else 0 := by
      by_cases hz : z = b
      · simp only [hz, ite_true, mul_assoc, ← Finset.mul_sum, hfactor]
      · simp [hz]
    simp_rw [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hTV, ← Known.bec_capacity hε₀ hε₁]
  exact (hgarble ▸ mutualInfo_channel_right_le (E.joint P) D).trans
    (Known.mutualInfo_le_capacity E P)

/-- Bhattacharyya affinity of two finite distributions. -/
noncomputable def traceAffinity (P Q : ProbDist Y) : ℝ :=
  ∑ y, Real.sqrt (P.pmf y * Q.pmf y)

/-- Le Cam's total variation versus affinity bound, in the conventions of the paper. -/
theorem tvDistance_le_sqrt_one_sub_affinity_sq (P Q : ProbDist Y) :
    tvDistance P Q ≤ Real.sqrt (1 - traceAffinity P Q ^ 2) := by
  classical
  let a (y : Y) := Real.sqrt (P.pmf y)
  let b (y : Y) := Real.sqrt (Q.pmf y)
  have ha (y : Y) : 0 ≤ a y := Real.sqrt_nonneg _
  have hb (y : Y) : 0 ≤ b y := Real.sqrt_nonneg _
  have ha2 (y : Y) : a y ^ 2 = P.pmf y := Real.sq_sqrt (P.nonneg y)
  have hb2 (y : Y) : b y ^ 2 = Q.pmf y := Real.sq_sqrt (Q.nonneg y)
  have hz (y : Y) : |P.pmf y - Q.pmf y| = |a y - b y| * (a y + b y) := by
    rw [← ha2, ← hb2, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (ha y) (hb y)), mul_comm]
  have hρ : (∑ y, a y * b y) = traceAffinity P Q := by
    unfold traceAffinity
    exact Finset.sum_congr rfl fun y _ => (Real.sqrt_mul (P.nonneg y) _).symm
  have hminus : ∑ y, |a y - b y| ^ 2 = 2 - 2 * traceAffinity P Q := by
    simp only [sq_abs, sub_sq, ha2, hb2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show (∑ y, 2 * a y * b y) = 2 * ∑ y, a y * b y by simp [Finset.mul_sum, mul_assoc],
      P.sum_one, Q.sum_one, hρ]
    ring
  have hplus : ∑ y, (a y + b y) ^ 2 = 2 + 2 * traceAffinity P Q := by
    simp_rw [add_sq, ha2, hb2, Finset.sum_add_distrib]
    rw [show (∑ y, 2 * a y * b y) = 2 * ∑ y, a y * b y by simp [Finset.mul_sum, mul_assoc],
      P.sum_one, Q.sum_one, hρ] <;> ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => |a y - b y|) (fun y => a y + b y)
  simp_rw [← hz, hminus, hplus] at h
  have hsq : tvDistance P Q ^ 2 ≤ 1 - traceAffinity P Q ^ 2 := by
    unfold tvDistance
    nlinarith only [h]
  exact Real.le_sqrt_of_sq_le hsq

/-- Independent repeated trace laws multiply their Bhattacharyya affinity. -/
theorem traceAffinity_power_rows {X : Type*} [Fintype X] (W : DMC X Y)
    (k : ℕ) (x x' : X) :
    traceAffinity (dmcRow (W.power k) (fun _ => x)) (dmcRow (W.power k) (fun _ => x')) =
      (traceAffinity (dmcRow W x) (dmcRow W x')) ^ k := by
  classical
  simp only [traceAffinity, dmcRow, DMC.power, ← Finset.prod_mul_distrib]
  simp_rw [Real.sqrt_prod _ (fun i _ => mul_nonneg (W.nonneg x _) (W.nonneg x' _))]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Y) => Real.sqrt (W.trans x y * W.trans x' y))]
  simp

/-- The binary-input capacity deficit is at least half the squared affinity.
This is the binary-channel step in Theorem 2(a). -/
theorem binaryCapacity_deficit_ge_affinity_sq (W : DMC Bool Y) :
    traceAffinity (dmcRow W false) (dmcRow W true) ^ 2 / 2 ≤ 1 - W.capacity := by
  let P := dmcRow W false
  let Q := dmcRow W true
  have hprod (y : Y) : (Real.sqrt (P.pmf y * Q.pmf y)) ^ 2 ≤ P.pmf y * Q.pmf y :=
    (Real.sq_sqrt (mul_nonneg (P.nonneg y) (Q.nonneg y))).le
  have hb := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun y _ => P.nonneg y) (fun y _ => Q.nonneg y) (fun y _ => hprod y)
  rw [P.sum_one, Q.sum_one, one_mul] at hb
  change traceAffinity P Q ^ 2 ≤ 1 at hb
  have hroot : Real.sqrt (1 - traceAffinity P Q ^ 2) ≤ 1 - traceAffinity P Q ^ 2 / 2 :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith [sq_nonneg (traceAffinity P Q ^ 2)])
  have h := (binaryCapacity_le_tv W).trans
    ((tvDistance_le_sqrt_one_sub_affinity_sq P Q).trans hroot)
  change W.capacity ≤ 1 - traceAffinity P Q ^ 2 / 2 at h
  linarith

/-- The strict positivity of the mixed-symbol event polynomial in Theorem 3(b). -/
theorem mixedTraceMass_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {T : ℕ} (hT : 2 ≤ T) :
    0 < (2 * q - q ^ 2) ^ T - 2 * q ^ T + q ^ (2 * T) := by
  have hleft : q ^ 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sq_nonneg q)
  have hd : 0 < q * (1 - q) := mul_pos hq (sub_pos.mpr hq1)
  have hright : 2 * q - q ^ 2 ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ 2 * q - q ^ 2
    nlinarith
  have hne : q ^ 2 ≠ 2 * q - q ^ 2 := by
    intro he
    nlinarith
  have hs :=
    (strictConvexOn_pow hT).2 hleft hright hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ) / 2 * q ^ 2 + 1 / 2 * (2 * q - q ^ 2) = q by ring,
    ← pow_mul] at hs
  linarith

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit
