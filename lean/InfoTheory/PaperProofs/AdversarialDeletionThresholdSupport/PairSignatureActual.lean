import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairRegularWord
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignaturePigeonhole
import Mathlib.Data.Rat.Cast.CharZero

/-! Literal signature fields of a regular majority-normalized binary word. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- A stored number bounded by the original binary block length. -/
def pairSignatureWordDigit (n x : ℕ) : Fin (n+1) := ⟨min n x,by omega⟩

theorem pairSignatureWordDigit_eq (n : ℕ) {x y : ℕ} (hx : x≤n) (hy : y≤n) :
    pairSignatureWordDigit n x = pairSignatureWordDigit n y ↔ x=y := by
  rw [Fin.ext_iff]
  simp only [pairSignatureWordDigit,min_eq_right hx,min_eq_right hy]

noncomputable def pairThresholdNumerator {l : ℕ} (i : Fin l) : ℕ := (pairThresholdAt i.val).val.num.natAbs

noncomputable def pairThresholdDenominator {l : ℕ} (i : Fin l) : ℕ := (pairThresholdAt i.val).val.den

theorem pairThresholdFrac {l : ℕ} (i : Fin l) :
    (pairThresholdAt i.val).val = (pairThresholdNumerator i : ℚ)/pairThresholdDenominator i := by
  have hi := Rat.num_pos.mpr (zero_lt_one.trans_le (pairThresholdAt i.val).property)
  have he := Int.natAbs_of_nonneg hi.le
  unfold pairThresholdNumerator pairThresholdDenominator
  exact (Rat.num_div_den _).symm.trans (by exact congrArg (fun x : ℤ => (x : ℚ)/(pairThresholdAt i.val).val.den) he.symm)

/-- The actual exceptional flag at the chosen depth, using the paper's tests. -/
noncomputable def pairWordExceptional (w : List Bool) (l d : ℕ) (i : Fin (2^d)) : Bool := by
  classical
  let T := pairWordPaddedLogLength w
  let Γ := pairThresholdRationals l
  let hΓ := pairThresholdRationals_pos l
  exact decide (regularityDyadicExceptionalBlock (pairPaddedGap (pairWordGaps w))
    (regularityCoordinate T l Γ hΓ) (regularityCoordinate_last_le T l Γ hΓ) T d l i)

/-- The actual block width selected by the manuscript's deficit cutoff. -/
noncomputable def pairWordSelectedWidth (w : List Bool) (d i : ℕ) : ℕ :=
  pairSelectedWidth (fun j => ((pairWordFullBlock w d i).getD j 0 : ℝ)) (2^(pairWordPaddedLogLength w-d))

/-- The local good flag is completely determined by the recorded exceptional
bit and the recorded number of zeros. -/
noncomputable def pairWordGoodBlock (w : List Bool) (l d : ℕ) (i : Fin (2^d)) : Bool :=
  !pairWordExceptional w l d i && decide ((pairWordFullBlock w d i.val).sum ≤ 2*2^(pairWordPaddedLogLength w-d))

/-- The manuscript's signature record of one actual full block. -/
noncomputable def pairActualBlockRecord (n l : ℕ) (w : List Bool) (d : ℕ) (i : Fin (2^d)) :
    PairSignatureBlock n (pairThresholdNumerator (l:=l)) := by
  let B := 2^(pairWordPaddedLogLength w-d)
  let v := pairWordSelectedWidth w d i.val
  let g := fun j => (pairWordFullBlock w d i.val).getD j 0
  let digit (j : Fin l) : Fin (pairThresholdNumerator j*n^2+1) :=
    ⟨min (pairDeficitNumerator g B (pairThresholdNumerator j) (pairThresholdDenominator j) v)
      (pairThresholdNumerator j*n^2), by omega⟩
  exact ⟨pairWordExceptional w l d i,pairSignatureWordDigit n (pairWordFullBlock w d i.val).sum,
    if pairWordGoodBlock w l d i then some (pairSignatureWordDigit n v, if 0<v then some digit else none) else none⟩

/-- There are at most `2^d` full blocks in the actual unpadded word. -/
theorem pairWordFullBlockCount_le (w : List Bool) {d : ℕ} (hd : d≤pairWordPaddedLogLength w) :
    pairWordMajorityCount w/2^(pairWordPaddedLogLength w-d)≤2^d := by
  let T := pairWordPaddedLogLength w
  let B := 2^(T-d)
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : 2^d*B=2^T := by dsimp only [B]; rw [← pow_add,Nat.add_sub_of_le hd]
  have hM : pairWordMajorityCount w≤2^T := Nat.le_pow_clog (by decide) _
  have hdiv := Nat.div_le_div_right (hM.trans_eq hpow.symm) (c:=B)
  simpa only [Nat.mul_div_cancel _ hB] using hdiv

/-- The actual signature used for the quasipolynomial pigeonhole extraction. -/
noncomputable def pairActualSignature (n l : ℕ) (w : List Bool) (d : ℕ)
    (hd : d≤pairWordPaddedLogLength w) : PairSignatureRecords n (pairThresholdNumerator (l:=l)) := by
  let k := pairWordMajorityCount w/2^(pairWordPaddedLogLength w-d)
  have hk : k≤2^d := pairWordFullBlockCount_le w hd
  exact ⟨⟨pairMajorityFlag w,pairSignatureWordDigit n (pairWordMajorityCount w),
      pairSignatureWordDigit n (pairWordLeadingZeros w),pairSignatureWordDigit n d,
      pairSignatureWordDigit n (pairWordRemainder w d).sum⟩,
    List.ofFn (fun i : Fin k => pairActualBlockRecord n l w d ⟨i.val,i.isLt.trans_le hk⟩)⟩

/-- The literal records produced by the regular depth are within the
counting bound already checked for Lemma 8. -/
theorem pairActualSignature_depthSlots (n l : ℕ) (w : List Bool) (s : ℕ)
    (hs : s≤regularityDepthBudget l (2^pairWordPaddedLogLength w)+1)
    (hd : s*l≤pairWordPaddedLogLength w) :
    (pairActualSignature n l w (s*l) hd).2.length ≤
      pairSignatureDepthSlots l (2^pairWordPaddedLogLength w) (densityLossConstant l) := by
  unfold pairActualSignature
  simp only [List.length_ofFn]
  apply (pairWordFullBlockCount_le w hd).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold regularityDepthBudget at hs
  simp only [InfoTheory.log2,Real.logb,Nat.cast_pow,Nat.cast_ofNat] at hs ⊢
  exact Nat.mul_le_mul_right l hs

private theorem pairActualBlock_selected_le (w : List Bool) (d i : ℕ) :
    pairWordSelectedWidth w d i ≤ 2^(pairWordPaddedLogLength w-d) :=
  (pairSelectedWidth_spec _ _).1

/-- Equality of literal block records identifies all the data used by the
block estimate, including exact normalized profiles at every stage threshold. -/
theorem pairActualBlockRecord_common {n l : ℕ} (x y : List Bool) {dx dy : ℕ}
    (i : Fin (2^dx)) (j : Fin (2^dy))
    (hwidth : 2^(pairWordPaddedLogLength x-dx) = 2^(pairWordPaddedLogLength y-dy))
    (hBn : 2^(pairWordPaddedLogLength x-dx)≤n)
    (hLenX : (pairWordFullBlock x dx i.val).length=2^(pairWordPaddedLogLength x-dx))
    (hLenY : (pairWordFullBlock y dy j.val).length=2^(pairWordPaddedLogLength y-dy))
    (hZx : (pairWordFullBlock x dx i.val).sum≤n) (hZy : (pairWordFullBlock y dy j.val).sum≤n)
    (he : pairActualBlockRecord n l x dx i = pairActualBlockRecord n l y dy j) :
    let B := 2^(pairWordPaddedLogLength x-dx)
    let gx := fun a => (pairWordFullBlock x dx i.val).getD a 0
    let gy := fun a => (pairWordFullBlock y dy j.val).getD a 0
    let v := pairWordSelectedWidth x dx i.val
    pairWordExceptional x l dx i = pairWordExceptional y l dy j ∧
    (pairWordFullBlock x dx i.val).sum = (pairWordFullBlock y dy j.val).sum ∧
    pairWordGoodBlock x l dx i = pairWordGoodBlock y l dy j ∧
    (pairWordGoodBlock x l dx i = true → pairWordSelectedWidth y dy j.val = v ∧
      ∀ t ≥ 0, 1+t ∈ pairThresholdReals l →
        pairNormalizedExcess (fun a => (gx a : ℝ)) B v t = pairNormalizedExcess (fun a => (gy a : ℝ)) B v t) := by
  let B := 2^(pairWordPaddedLogLength x-dx)
  let gx := fun a => (pairWordFullBlock x dx i.val).getD a 0
  let gy := fun a => (pairWordFullBlock y dy j.val).getD a 0
  let vx := pairWordSelectedWidth x dx i.val
  let vy := pairWordSelectedWidth y dy j.val
  have hEx : pairWordExceptional x l dx i = pairWordExceptional y l dy j := congrArg Prod.fst he
  have hz := (pairSignatureWordDigit_eq n hZx hZy).mp (congrArg (fun b : PairSignatureBlock n _ => b.2.1) he)
  have hG : pairWordGoodBlock x l dx i = pairWordGoodBlock y l dy j := by
    unfold pairWordGoodBlock
    rw [hEx,hz,hwidth]
  refine ⟨hEx,hz,hG,?_⟩
  intro hgood
  have hgood' : pairWordGoodBlock y l dy j = true := hG.symm.trans hgood
  have hdx := (pairActualBlock_selected_le x dx i.val).trans hBn
  have hdy := (pairActualBlock_selected_le y dy j.val).trans (hwidth ▸ hBn)
  have hw := congrArg (fun b : PairSignatureBlock n _ => b.2.2) he
  dsimp only [pairActualBlockRecord] at hw
  simp only [hgood,hgood',ite_true,Option.some.injEq] at hw
  have hv : vx=vy := (pairSignatureWordDigit_eq n hdx hdy).mp (congrArg Prod.fst hw)
  refine ⟨hv.symm,?_⟩
  intro t ht hmember
  have hzsum : (∑ a ∈ Finset.range B, gx a) = ∑ a ∈ Finset.range B, gy a := by
    have hwin (xs : List ℕ) (hxs : xs.length=B) : (∑ a ∈ Finset.range B, xs.getD a 0) = xs.sum := by
      have h := windowZeroCount_list xs 0 B
      rw [List.drop_zero,← hxs,List.take_length] at h
      simp only [windowZeroCount,zero_add,← Nat.cast_sum] at h
      exact Nat.cast_injective (by simpa only [hxs] using h)
    rw [hwin _ hLenX,hwin _ (hLenY.trans hwidth.symm),hz]
  change pairNormalizedExcess (fun i => (gx i : ℝ)) B vx t = pairNormalizedExcess (fun i => (gy i : ℝ)) B vx t
  by_cases hzero : vx=0
  · unfold pairNormalizedExcess pairBlockDensity
    have hZ : windowZeroCount (fun a => (gx a : ℝ)) 0 B = windowZeroCount (fun a => (gy a : ℝ)) 0 B := by
      simp only [windowZeroCount,zero_add,← Nat.cast_sum,hzsum]
    rw [hZ,hzero]
    simp [slidingDeficit,windowZeroCount]
  have hvp : 0 < vx := Nat.pos_of_ne_zero hzero
  obtain ⟨r,hr⟩ := (pairThresholdReals_mem_iff l (1+t)).mp hmember
  have hden : 0 < pairThresholdDenominator r := (pairThresholdAt r.val).val.pos
  have hpq : 1+t=(pairThresholdNumerator r : ℝ)/pairThresholdDenominator r := by
    rw [← hr,pairThresholdFrac]
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hd := congrArg Prod.snd hw
  change (if 0<vx then some _ else none) = (if 0<vy then some _ else none) at hd
  rw [if_pos hvp,if_pos (hv ▸ hvp)] at hd
  have hval := congrArg (fun ds => (ds r).val) (Option.some.inj hd)
  have hxB : vx≤B := pairActualBlock_selected_le x dx i.val
  have hyB : vy≤2^(pairWordPaddedLogLength y-dy) := pairActualBlock_selected_le y dy j.val
  have hxNum := pairDeficitNumerator_le gx (p:=pairThresholdNumerator r) (q:=pairThresholdDenominator r) hvp hxB hBn
  have hyNum := pairDeficitNumerator_le gy (p:=pairThresholdNumerator r) (q:=pairThresholdDenominator r)
    (hv ▸ hvp) hyB (hwidth ▸ hBn)
  change min (pairDeficitNumerator gx B (pairThresholdNumerator r) (pairThresholdDenominator r) vx)
      (pairThresholdNumerator r*n^2) =
    min (pairDeficitNumerator gy (2^(pairWordPaddedLogLength y-dy)) (pairThresholdNumerator r)
      (pairThresholdDenominator r) vy) (pairThresholdNumerator r*n^2) at hval
  rw [min_eq_left hxNum,min_eq_left hyNum,← hwidth,← hv] at hval
  exact pairNormalizedExcess_eq_of_signature gx gy hden hvp hpq hzsum hval

private theorem pairWord_gapSum_le (w : List Bool) : (pairWordGaps w).sum ≤ w.length := by
  have h := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w) w)).2
  have hh := pairCountBits (pairOrientWord (pairMajorityFlag w) w)
  change pairWordLeadingZeros w+(pairWordGaps w).sum = _ at h
  rw [pairOrientWord_length] at hh
  omega

private theorem pairGapSum_sublist {L R : List ℕ} (h : L.Sublist R) : L.sum ≤ R.sum := by
  induction h <;> simp [*,List.sum_cons] at * <;> omega

theorem pairWordLeadingZeros_le (w : List Bool) : pairWordLeadingZeros w ≤ w.length := by
  have h := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w) w)).2
  change pairWordLeadingZeros w+(pairWordGaps w).sum = _ at h
  have hh := pairCountBits (pairOrientWord (pairMajorityFlag w) w)
  rw [pairOrientWord_length] at hh
  omega

theorem pairWordFullBlock_sum_le (w : List Bool) (d i : ℕ) : (pairWordFullBlock w d i).sum ≤ w.length := by
  unfold pairWordFullBlock
  have hsub : ((pairWordGaps w).drop (i*2^(pairWordPaddedLogLength w-d))).take (2^(pairWordPaddedLogLength w-d)) <+
      pairWordGaps w := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  exact (pairGapSum_sublist hsub).trans (pairWord_gapSum_le w)

theorem pairWordRemainder_sum_le (w : List Bool) (d : ℕ) : (pairWordRemainder w d).sum ≤ w.length :=
  (pairGapSum_sublist (List.drop_sublist _ _)).trans (pairWord_gapSum_le w)

theorem pairWordPaddedLogLength_le (w : List Bool) : pairWordPaddedLogLength w ≤ w.length := by
  have hh : pairWordMajorityCount w≤2^pairWordMajorityCount w := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2))
  exact (Nat.clog_le_of_le_pow hh).trans (pairWordMajorityCount_bounds w).2

/-- Equal literal signatures identify all actual global fields. -/
theorem pairActualSignature_common_header {n l : ℕ} (x y : List Bool) {dx dy : ℕ}
    (h : x.length=n) (h' : y.length=n)
    (hdx : dx≤pairWordPaddedLogLength x) (hdy : dy≤pairWordPaddedLogLength y)
    (he : pairActualSignature n l x dx hdx = pairActualSignature n l y dy hdy) :
    pairMajorityFlag x=pairMajorityFlag y ∧ pairWordMajorityCount x=pairWordMajorityCount y ∧
      pairWordLeadingZeros x=pairWordLeadingZeros y ∧ dx=dy ∧
      (pairWordRemainder x dx).sum=(pairWordRemainder y dy).sum := by
  have hHead := congrArg Prod.fst he
  have hM := congrArg (fun hd => hd.2.1) hHead
  have hZ := congrArg (fun hd => hd.2.2.1) hHead
  have hD := congrArg (fun hd => hd.2.2.2.1) hHead
  have hR := congrArg (fun hd => hd.2.2.2.2) hHead
  have hMx := (pairWordMajorityCount_bounds x).2.trans_eq h
  have hMy := (pairWordMajorityCount_bounds y).2.trans_eq h'
  have hZx := (pairWordLeadingZeros_le x).trans_eq h
  have hZy := (pairWordLeadingZeros_le y).trans_eq h'
  have hDx := (hdx.trans (pairWordPaddedLogLength_le x)).trans_eq h
  have hDy := (hdy.trans (pairWordPaddedLogLength_le y)).trans_eq h'
  have hRx := (pairWordRemainder_sum_le x dx).trans_eq h
  have hRy := (pairWordRemainder_sum_le y dy).trans_eq h'
  exact ⟨congrArg Prod.fst hHead,(pairSignatureWordDigit_eq n hMx hMy).mp hM,
    (pairSignatureWordDigit_eq n hZx hZy).mp hZ,(pairSignatureWordDigit_eq n hDx hDy).mp hD,
    (pairSignatureWordDigit_eq n hRx hRy).mp hR⟩

/-- The full block records at the same position in equal signatures are equal. -/
theorem pairActualSignature_common_block {n l : ℕ} (x y : List Bool) {dx dy : ℕ}
    (hdx : dx≤pairWordPaddedLogLength x) (hdy : dy≤pairWordPaddedLogLength y)
    (he : pairActualSignature n l x dx hdx = pairActualSignature n l y dy hdy)
    (i : ℕ) (hix : i<pairWordCompleteBlockCount x dx) (hiy : i<pairWordCompleteBlockCount y dy) :
    pairActualBlockRecord n l x dx ⟨i,hix.trans_le (pairWordFullBlockCount_le x hdx)⟩ =
    pairActualBlockRecord n l y dy ⟨i,hiy.trans_le (pairWordFullBlockCount_le y hdy)⟩ := by
  have hh := congrArg (fun s : PairSignatureRecords n _ => s.2[i]?) he
  change i < pairWordMajorityCount x/2^(pairWordPaddedLogLength x-dx) at hix
  change i < pairWordMajorityCount y/2^(pairWordPaddedLogLength y-dy) at hiy
  simpa only [pairActualSignature,List.getElem?_ofFn,Option.some.injEq,hix,hiy,dif_pos] using hh

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
