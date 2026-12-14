import InfoTheory.PaperProofs.PentagonFourierRigidity

/-!
The right derivative in Proposition 1 of the pentagon converse, computed from the product
channel. Its equality condition is expressed in terms of all single-coordinate outputs.
-/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open PentagonFourierRigidity
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Add `s` in coordinate `i`, keeping the other coordinates fixed. -/
def singleShift (x : Fin n → ZMod 5) (i : Fin n) (s : ZMod 5) : Fin n → ZMod 5 :=
  fun j => if j = i then x j + s else x j

private theorem singleShift_eq_iff {x y : Fin n → ZMod 5} (i : Fin n) (s : ZMod 5)
    (h : ∀ j ≠ i, y j = x j) :
    y = singleShift x i s ↔ y i - x i = s := by
  constructor
  · intro hy
    have hi := congrFun hy i
    simp [singleShift] at hi
    rw [hi, add_sub_cancel_left]
  · intro hy
    funext j
    by_cases hj : j = i
    · subst j
      simpa [singleShift, add_comm] using sub_eq_iff_eq_add.mp hy
    · simp [singleShift, hj, h j hj]

private def channelSlope (d : ZMod 5) : ℝ :=
  if d = 0 then -1 else if d = 1 ∨ d = -1 then 1 / 2 else 0

private theorem hasDerivAt_chan_zero (d : ZMod 5) :
    HasDerivAt (fun ε => chan ε d) (channelSlope d) 0 := by
  by_cases h0 : d = 0
  · simpa [chan, channelSlope, h0] using (hasDerivAt_id (0 : ℝ)).const_sub 1
  · by_cases h1 : d = 1 ∨ d = -1
    · simpa [chan, channelSlope, h0, h1] using (hasDerivAt_id (0 : ℝ)).div_const 2
    · simpa [chan, channelSlope, h0, h1] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

private def coordinateSlope (x y : Fin n → ZMod 5) (i : Fin n) : ℝ :=
  (if y = x then -1 else 0) +
    (if y = singleShift x i 1 then 1 / 2 else 0) +
    (if y = singleShift x i (-1) then 1 / 2 else 0)

private theorem channel_product_summand (x y : Fin n → ZMod 5) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, chan 0 (y j - x j)) * channelSlope (y i - x i) =
      coordinateSlope x y i := by
  classical
  by_cases h : ∀ j ≠ i, y j = x j
  · have hprod : (∏ j ∈ Finset.univ.erase i, chan 0 (y j - x j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [chan, h j (Finset.ne_of_mem_erase hj)]
    have hzero : singleShift x i 0 = x := by
      funext j
      simp [singleShift]
    have hdiag := singleShift_eq_iff i 0 h
    rw [hzero] at hdiag
    simp only [hprod, one_mul, coordinateSlope, hdiag, singleShift_eq_iff i 1 h,
      singleShift_eq_iff i (-1) h]
    by_cases h0 : y i - x i = 0
    · simp (config := {decide := true}) [channelSlope, h0]
    · by_cases h1 : y i - x i = 1
      · simp (config := {decide := true}) [channelSlope, h0, h1]
      · by_cases hm : y i - x i = -1 <;>
          simp (config := {decide := true}) [channelSlope, h0, h1, hm]
  · push Not at h
    obtain ⟨j, hji, hne⟩ := h
    have hprod : (∏ k ∈ Finset.univ.erase i, chan 0 (y k - x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) <| by
        simp [chan, sub_ne_zero.mpr hne]
    have hshift (s : ZMod 5) : y ≠ singleShift x i s := by
      intro hy
      apply hne
      simpa [singleShift, hji] using congrFun hy j
    have hdiag : y ≠ x := fun hy => hne (congrFun hy j)
    simp [coordinateSlope, hprod, hdiag, hshift]

private theorem hasDerivAt_Wn_zero (x y : Fin n → ZMod 5) :
    HasDerivAt (fun ε => Wn ε x y) (∑ i, coordinateSlope x y i) 0 := by
  have h := HasFDerivAt.finsetProd (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_chan_zero (y i - x i)).hasFDerivAt
  simpa only [Wn, sum_apply, smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_one,
    channel_product_summand] using h.hasDerivAt

private theorem NA_self {A : Finset (Fin n → ZMod 5)} (hA : IsIndepSet (G n) A)
    {x : Fin n → ZMod 5} (hx : x ∈ A) : NA A x = 1 := by
  classical
  have hfilter : A.filter (Compat x) = {x} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hxy | hxy⟩
      · exact hxy
      · exact (hA y hy x hx hxy).elim
    · rintro rfl
      exact ⟨hx, Or.inl rfl⟩
  simp [NA, hfilter]

private def shiftLogSum (A : Finset (Fin n → ZMod 5)) (x : Fin n → ZMod 5) (i : Fin n) : ℝ :=
  Real.logb 2 (NA A (singleShift x i 1)) + Real.logb 2 (NA A (singleShift x i (-1)))

/-- The derivative from the sum over all positive and negative single-coordinate shifts. -/
def pairingSlope (A : Finset (Fin n → ZMod 5)) : ℝ :=
  -(∑ x ∈ A, ∑ i,
    (Real.logb 2 (NA A (singleShift x i 1)) + Real.logb 2 (NA A (singleShift x i (-1))))) /
      (2 * (n : ℝ) * (A.card : ℝ))

private theorem hasDerivAt_expectedLog_zero {A : Finset (Fin n → ZMod 5)}
    (hA : IsIndepSet (G n) A) {x : Fin n → ZMod 5} (hx : x ∈ A) :
    HasDerivAt (fun ε => ∑ y, Wn ε x y * Real.logb 2 (NA A y))
      ((∑ i, shiftLogSum A x i) / 2) 0 := by
  classical
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) =>
    (hasDerivAt_Wn_zero x y).mul_const (Real.logb 2 (NA A y))
  convert h using 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [coordinateSlope, add_mul, ite_mul, Finset.sum_add_distrib, NA_self hA hx,
    shiftLogSum]
  ring

/-- The actual normalized Forney functional has the shift-sum derivative at zero. -/
theorem hasDerivAt_forney_pairingSlope {A : Finset (Fin n → ZMod 5)}
    (hA : IsIndepSet (G n) A) :
    HasDerivAt (fun ε => forney ε A / (n : ℝ)) (pairingSlope A) 0 := by
  have h := HasDerivAt.fun_sum (u := A) fun _ hx => hasDerivAt_expectedLog_zero hA hx
  have hquot : HasDerivAt (fun ε => forney ε A / (n : ℝ))
      (-((∑ x ∈ A, (∑ i, shiftLogSum A x i) / 2) / (A.card : ℝ)) / (n : ℝ)) 0 :=
    ((h.div_const (A.card : ℝ)).const_sub (Real.logb 2 A.card)).div_const (n : ℝ)
  have hs : -((∑ x ∈ A, (∑ i, shiftLogSum A x i) / 2) / (A.card : ℝ)) / (n : ℝ) =
      pairingSlope A := by
    simp only [pairingSlope, shiftLogSum, ← Finset.sum_div, ← neg_div, div_div]
    congr 1
    ring
  exact hs ▸ hquot

private theorem two_le_NA_singleShift {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A)
    {x : Fin n → ZMod 5} (hx : x ∈ A) (i : Fin n) {s : ZMod 5}
    (hs : s = 1 ∨ s = -1) : 2 ≤ NA A (singleShift x i s) := by
  apply two_le_NA hA
  intro hy
  have hc : Compat x (singleShift x i s) := by
    rw [compat_iff]
    intro j
    by_cases hj : j = i
    · simpa [singleShift, hj, add_sub_cancel_left] using
        (Or.inr hs : s = 0 ∨ s = 1 ∨ s = -1)
    · simp [singleShift, hj]
  rcases hc with he | hadj
  · have hi : x i + s = x i := by simpa [singleShift] using congrFun he i
    have hs0 : s = 0 := by
      exact add_left_cancel (hi.trans (add_zero _).symm)
    rcases hs with rfl | rfl <;> exact (show (_ : ZMod 5) ≠ 0 by decide) hs0
  · exact hA.1 (singleShift x i s) hy x hx hadj

private theorem one_le_logb_of_two_le {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Real.logb 2 k := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)

private theorem logb_eq_one_iff {k : ℕ} (hk : 2 ≤ k) : Real.logb 2 k = 1 ↔ k = 2 := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  constructor
  · intro h
    have hh : (k : ℝ) = 2 :=
      Real.logb_injOn_pos (by norm_num) hkpos (show (0 : ℝ) < 2 by norm_num) h
    exact_mod_cast hh
  · rintro rfl
    rfl

/-- Proposition 1's right-slope bound and the equivalent condition on the counts
at every single-coordinate shift of a maximum independent set. -/
theorem forney_pairing_right_slope {A : Finset (Fin n → ZMod 5)}
    (hn : 0 < n) (hA : IsMaxIndep A) :
    let slope := derivWithin (fun ε => forney ε A / (n : ℝ)) (Set.Ici 0) 0
    slope = pairingSlope A ∧ slope ≤ -1 ∧
      (slope = -1 ↔ ∀ x ∈ A, ∀ i,
        NA A (singleShift x i 1) = 2 ∧ NA A (singleShift x i (-1)) = 2) := by
  classical
  dsimp only
  have hderiv := (hasDerivAt_forney_pairingSlope hA.1).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  rw [hderiv.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (0 : ℝ) < A.card := by rw [hA.2]; positivity
  have hden : 0 < 2 * (n : ℝ) * (A.card : ℝ) := by positivity
  have hp (x) (hx : x ∈ A) (i) :
      2 ≤ NA A (singleShift x i 1) := two_le_NA_singleShift hA hx i (Or.inl rfl)
  have hm (x) (hx : x ∈ A) (i) :
      2 ≤ NA A (singleShift x i (-1)) := two_le_NA_singleShift hA hx i (Or.inr rfl)
  let gap x i := shiftLogSum A x i - 2
  have hgap x (hx : x ∈ A) i : 0 ≤ gap x i := by
    dsimp [gap, shiftLogSum]
    linarith [one_le_logb_of_two_le (hp x hx i), one_le_logb_of_two_le (hm x hx i)]
  have hsum : (∑ x ∈ A, ∑ i, gap x i) =
      (∑ x ∈ A, ∑ i, shiftLogSum A x i) - 2 * (n : ℝ) * (A.card : ℝ) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∑ x ∈ A, ∑ i, gap x i :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun i _ => hgap x hx i
  refine ⟨rfl, ?_, ?_⟩
  · rw [pairingSlope, div_le_iff₀ hden]
    rw [hsum] at hnonneg
    simp only [shiftLogSum] at hnonneg
    linarith
  · rw [pairingSlope, div_eq_iff hden.ne']
    have heq : -(∑ x ∈ A, ∑ i, shiftLogSum A x i) =
        -1 * (2 * (n : ℝ) * (A.card : ℝ)) ↔ (∑ x ∈ A, ∑ i, gap x i) = 0 := by
      rw [hsum]
      constructor <;> intro h <;> linarith
    change (-(∑ x ∈ A, ∑ i, shiftLogSum A x i) = _) ↔ _
    rw [heq, Finset.sum_eq_zero_iff_of_nonneg
      (fun x hx => Finset.sum_nonneg fun i _ => hgap x hx i)]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgap x hx i)]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    dsimp [gap, shiftLogSum]
    rw [← logb_eq_one_iff (hp x hx i), ← logb_eq_one_iff (hm x hx i)]
    constructor
    · intro h
      have hplus := one_le_logb_of_two_le (hp x hx i)
      have hminus := one_le_logb_of_two_le (hm x hx i)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hplus, hminus⟩
      linarith

end

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
