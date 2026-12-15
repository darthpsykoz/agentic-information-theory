import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignatureWidth

/-! Realizing all local and global data of an actual signature class. -/

open scoped BigOperators List
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem pairSumBlockGaps_flatten {k : ℕ} (f : Fin k → List ℕ) :
    (List.ofFn f).flatten.sum = ∑ i, (f i).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.ofFn_succ,List.flatten_cons,List.sum_append,Fin.sum_univ_succ]; rw [ih]

private theorem pairLengthBlockGaps_flatten {k : ℕ} (f : Fin k → List ℕ) :
    (List.ofFn f).flatten.length = ∑ i, (f i).length := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.ofFn_succ,List.flatten_cons,List.length_append,Fin.sum_univ_succ]; rw [ih]

set_option maxHeartbeats 2000000 in
/-- An actual class with a single regular signature contains the pair
claimed in Theorem 2, once its cardinality is at least the chosen stage. -/
theorem pairDistinct_of_actual_signatureClass (ε : ℚ) (hε : (ε : ℝ) ∈ Set.Ioc (0 : ℝ) (1/100)) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, 2≤l → (8/(ε : ℝ) ≤ (l : ℝ)) → ∀ {n : ℕ}, 0<n →
      ∀ (C : Finset (List Bool)) (hC : C.Nonempty), l≤C.card →
      (∀ w ∈ C, w.length=n) →
      ∀ d : ℕ, l≤d →
      ∀ (hd : ∀ w ∈ C, d≤pairWordPaddedLogLength w),
      (∀ x ∈ C, ∀ y ∈ C, ∀ hx : d≤pairWordPaddedLogLength x, ∀ hy : d≤pairWordPaddedLogLength y,
        pairActualSignature n l x d hx = pairActualSignature n l y d hy) →
      (∀ w ∈ C, let T := pairWordPaddedLogLength w
        let Γ := pairThresholdRationals l
        let cfg := regularityCoordinate T l Γ (pairThresholdRationals_pos l)
        let hL := regularityCoordinate_last_le T l Γ (pairThresholdRationals_pos l)
        let E := regularityDyadicExceptionalBlock (pairPaddedGap (pairWordGaps w)) cfg hL T d l
        d+l≤T ∧ regularityParentMass E*((2^T : ℕ) : ℝ) ≤ ((2^T : ℕ) : ℝ)/(l : ℝ) ∧
        (∀ i : Fin (2^d), (i.val+1)*2^(T-d)≤pairWordMajorityCount w → ¬ E i →
          regularityDyadicDensity (pairPaddedGap (pairWordGaps w)) T d i ≤ 2 →
          PairBlockLocalEstimates (pairWordFullBlock w d i.val) l (pairThresholdReals l))) →
      ∃ x ∈ C, ∃ y ∈ C, x≠y ∧ ∃ w : List Bool,
        ((1+pairGain)/2-(ε : ℝ))*(n : ℝ) ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y := by
  classical
  let Γ (l : ℕ) := pairThresholdReals (max 1 l)
  have hΓ₀ (l : ℕ) : (1 : ℝ) ∈ Γ l := pairThresholdReals_one (by omega)
  have hΓ₁ (q : ℚ) (hq : 1≤q) : ∃ s : ℕ, ∀ l ≥ s, (q : ℝ) ∈ Γ l := by
    obtain ⟨s,hs⟩ := pairThresholdReals_eventual q hq
    exact ⟨s,fun l hl => hs (max 1 l) (hl.trans (le_max_right _ _))⟩
  obtain ⟨l₀,hStage⟩ := pairDistinct_of_regular_signature ε hε Γ hΓ₀ hΓ₁
  refine ⟨l₀,?_⟩
  intro l hl hl₂ hstage n hn C hC hcard hw d hld hd hs hregular
  have hl' : 0<l := by omega
  have hΓ : Γ l = pairThresholdReals l := by simp [Γ,show 1≤l by omega]
  have hCn := hC
  obtain ⟨w₀,hw₀⟩ := hCn
  let u := pairMajorityFlag w₀
  let C' := C.image (pairOrientWord u)
  have hs' (w : List Bool) (hw' : w∈C) := hs w hw' w₀ hw₀ (hd w hw') (hd w₀ hw₀)
  have hhead (w : List Bool) (hw' : w∈C) :=
    pairActualSignature_common_header w w₀ (hw w hw') (hw w₀ hw₀) (hd w hw') (hd w₀ hw₀) (hs' w hw')
  have hu (w : List Bool) (hw' : w∈C) : pairMajorityFlag w=u := (hhead w hw').1
  let M := pairWordMajorityCount w₀
  let lead := pairWordLeadingZeros w₀
  let T := pairWordPaddedLogLength w₀
  let B : ℕ := 2^(T-d)
  let k := pairWordCompleteBlockCount w₀ d
  have hM (w : List Bool) (hw' : w∈C) : pairWordMajorityCount w=M := (hhead w hw').2.1
  have hT (w : List Bool) (hw' : w∈C) : pairWordPaddedLogLength w=T := congrArg (Nat.clog 2) (hM w hw')
  have hk (w : List Bool) (hw' : w∈C) : pairWordCompleteBlockCount w d=k := by
    unfold pairWordCompleteBlockCount k
    rw [hM w hw',hT w hw']
    rfl
  let block (w : List Bool) (i : Fin (k+1)) : List ℕ :=
    Fin.lastCases (pairWordRemainder w d) (fun j => pairWordFullBlock w d j.val) i
  let width (i : Fin (k+1)) : ℕ := Fin.lastCases (M%B) (fun _ => B) i
  let zeros (i : Fin (k+1)) : ℕ := (block w₀ i).sum
  let e : Fin k ↪ Fin (2^d) := Fin.castLEEmb (pairWordFullBlockCount_le w₀ (hd w₀ hw₀))
  have he (j : Fin k) : (e j).val=j.val := rfl
  let good (i : Fin (k+1)) : Bool := Fin.lastCases false (fun j => pairWordGoodBlock w₀ l d (e j)) i
  let selected (i : Fin (k+1)) : ℕ := Fin.lastCases 0 (fun j => pairWordSelectedWidth w₀ d j.val) i
  let H (i : Fin (k+1)) (t : ℝ) := pairNormalizedExcess (fun j => ((block w₀ i).getD j 0 : ℝ))
    (width i) (selected i) t
  let gaps (w : List Bool) := block (pairOrientWord u w)
  have hC' : C'.Nonempty := hC.image _
  have hinj : Function.Injective (pairOrientWord u) := Function.Involutive.injective (pairOrientWord_involutive u)
  have hcard' : l ≤ C'.card := by dsimp [C']; rwa [Finset.card_image_of_injective _ hinj]
  have hInv (w : List Bool) (hw' : w∈C') : pairOrientWord u w∈C := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw'
    rwa [pairOrientWord_involutive]
  have hlen' (w : List Bool) (hw' : w∈C') : w.length=n := by
    have h := hw (pairOrientWord u w) (hInv w hw')
    rw [pairOrientWord_length] at h
    exact h
  have hBlock (w : List Bool) (hw' : w∈C) (i : Fin (k+1)) :
      block w i = pairWordBlockGaps w d (Fin.cast (congrArg (·+1) (hk w hw').symm) i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [block,pairWordBlockGaps,Fin.cast_castSucc,Fin.cast_last]
  have hW (w : List Bool) (hw' : w∈C) (i : Fin (k+1)) : (block w i).length=width i := by
    rw [hBlock w hw' i,pairWordBlockGaps_length]
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [width,pairWordBlockWidth,Fin.cast_castSucc,Fin.cast_last,hM w hw',hT w hw',B]
  have hMatch (w : List Bool) (hw' : w∈C) (j : Fin k) := by
    let j' : Fin (pairWordCompleteBlockCount w d) := Fin.cast (hk w hw').symm j
    let i' : Fin (2^d) := ⟨j.val,j'.isLt.trans_le (pairWordFullBlockCount_le w (hd w hw'))⟩
    have hLen : (pairWordFullBlock w d j.val).length=2^(pairWordPaddedLogLength w-d) := pairWordFullBlock_length w d j'
    have hB' : B≤n := by
      have hj : (j.val+1)*B≤M := (Nat.mul_le_mul_right B j.isLt).trans (Nat.div_mul_le_self _ _)
      have h₁ : B≤(j.val+1)*B := by rw [Nat.add_mul,Nat.one_mul]; omega
      exact (h₁.trans (hj.trans (pairWordMajorityCount_bounds w₀).2)).trans_eq (hw w₀ hw₀)
    exact pairActualBlockRecord_common w w₀ i' (e j) (by rw [hT w hw'])
      (by rwa [hT w hw']) hLen (pairWordFullBlock_length w₀ d j)
      ((pairWordFullBlock_sum_le w d j.val).trans_eq (hw w hw'))
      ((pairWordFullBlock_sum_le w₀ d j.val).trans_eq (hw w₀ hw₀))
      (pairActualSignature_common_block w w₀ (hd w hw') (hd w₀ hw₀) (hs' w hw') _ j'.isLt j.isLt)
  have hZeros (w : List Bool) (hw' : w∈C) (i : Fin (k+1)) : (block w i).sum=zeros i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [block,zeros,Fin.lastCases_last] using (hhead w hw').2.2.2.2
    · simp only [block,zeros,Fin.lastCases_castSucc]
      exact (hMatch w hw' j).2.1
  have hSplit (w : List Bool) (hw' : w∈C) : (List.ofFn (block w)).flatten=pairWordGaps w := by
    have hf := funext (hBlock w hw')
    rw [hf, ← List.ofFn_congr (congrArg (·+1) (hk w hw'))]
    exact pairWordBlockGaps_flatten w d
  have hDecomp (w : List Bool) (hw' : w∈C') : w=List.replicate lead false++(List.ofFn (fun i => unitGapWord false (gaps w i))).flatten := by
    let x := pairOrientWord u w
    have hx := hInv w hw'
    have h := pairWordBlockGaps_expand x d
    rw [hu x hx] at h
    change pairOrientWord u (pairOrientWord u w) = _ at h
    rw [pairOrientWord_involutive,(hhead x hx).2.2.1] at h
    have hf : (List.ofFn (fun i => unitGapWord false (block x i))) =
        (List.ofFn fun i => unitGapWord false (pairWordBlockGaps x d i)) := by
      let f := fun i => unitGapWord false (pairWordBlockGaps x d i)
      have he := List.ofFn_congr (congrArg (·+1) (hk x hx)) f
      rw [he]
      refine congrArg List.ofFn (funext fun i => ?_)
      exact congrArg (unitGapWord false) (hBlock x hx i)
    change w=List.replicate lead false++(List.ofFn (fun i => unitGapWord false (block x i))).flatten
    rwa [hf]
  have hwSum : ∑ i, width i=M := by
    simp_rw [← hW w₀ hw₀]
    rw [← pairLengthBlockGaps_flatten,hSplit w₀ hw₀]
    rfl
  have hsize : lead+M+(∑ i, zeros i)=n := by
    unfold lead M zeros
    rw [← pairSumBlockGaps_flatten,hSplit w₀ hw₀]
    have hZ := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w₀) w₀)).2
    have hM' := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w₀) w₀)).1
    have hw' := pairCountBits (pairOrientWord (pairMajorityFlag w₀) w₀)
    rw [pairOrientWord_length,hw w₀ hw₀,← hZ,← hM'] at hw'
    dsimp only [pairWordLeadingZeros,pairWordMajorityCount,pairWordGaps]
    omega
  have hwidthBad : (∑ i, if good i=false ∧ zeros i≤2*width i then (width i : ℝ) else 0) ≤ 4*(M : ℝ)/l := by
    have hM' : 0<M := by have h := (pairWordMajorityCount_bounds w₀).1; change w₀.length≤2*M at h; rw [hw w₀ hw₀] at h; omega
    have hh := pairWordBadWidth_le w₀ hl' hld hM' (hd w₀ hw₀) (hregular w₀ hw₀).2.1
    exact hh
  have hgood (i : Fin (k+1)) (hi : good i=true) : l≤width i ∧ zeros i≤2*width i := by
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · simp [good]
    · intro hj
      simp only [good,Fin.lastCases_castSucc] at hj
      have hj' : (pairWordFullBlock w₀ d j.val).sum ≤ 2*B := by
        simp only [pairWordGoodBlock,Bool.and_eq_true,decide_eq_true_eq] at hj
        exact hj.2
      have h₁ := (hregular w₀ hw₀).1
      have h₂ : l≤T-d := by omega
      have h₃ := (Nat.le_of_lt (Nat.lt_pow_self (n:=l) (by decide : 1<2))).trans
        (Nat.pow_le_pow_right (by decide) h₂)
      simp only [width,zeros,block,Fin.lastCases_castSucc]
      exact ⟨h₃,hj'⟩
  have hLocal (w : List Bool) (hw' : w∈C') (i : Fin (k+1)) (hi : good i=true) :
      PairBlockLocalEstimates (gaps w i) (l:=l) (Γ l) ∧
      pairSelectedWidth (fun j => ((gaps w i).getD j 0 : ℝ)) (width i)=selected i ∧
      ∀ t ≥ 0, 1+t∈Γ l → pairNormalizedExcess (fun j => ((gaps w i).getD j 0 : ℝ)) (width i) (selected i) t=H i t := by
    let x := pairOrientWord u w
    have hx : x∈C := hInv w hw'
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · simp [good]
    · intro hj
      simp only [good,Fin.lastCases_castSucc] at hj
      let j' : Fin (pairWordCompleteBlockCount x d) := Fin.cast (hk x hx).symm j
      let u' : Fin (2^d) := ⟨j.val,j'.isLt.trans_le (pairWordFullBlockCount_le x (hd x hx))⟩
      have hc := hMatch x hx j
      have hgoodX : pairWordGoodBlock x l d u'=true := hc.2.2.1.trans hj
      have hsel := hc.2.2.2 hgoodX
      have hbits := hgoodX
      simp [pairWordGoodBlock, pairWordExceptional] at hbits
      have hex : ¬ regularityDyadicExceptionalBlock (pairPaddedGap (pairWordGaps x))
        (regularityCoordinate (pairWordPaddedLogLength x) l (pairThresholdRationals l) (pairThresholdRationals_pos l))
        (regularityCoordinate_last_le (pairWordPaddedLogLength x) l (pairThresholdRationals l) (pairThresholdRationals_pos l))
        (pairWordPaddedLogLength x) d l u' := hbits.1
      have hlen : (u'.val+1)*2^(pairWordPaddedLogLength x-d)≤pairWordMajorityCount x :=
        (Nat.mul_le_mul_right _ j'.isLt).trans (Nat.div_mul_le_self _ _)
      have hρ : regularityDyadicDensity (pairPaddedGap (pairWordGaps x)) (pairWordPaddedLogLength x) d u' ≤ 2 := by
        unfold regularityDyadicDensity regularityBlockStart
        let b : ℕ := 2^(pairWordPaddedLogLength x-d)
        have hb : 0<b := by dsimp [b]; positivity
        have hz : (gapCount (pairPaddedGap (pairWordGaps x)) ((u'.val*b : ℕ) : ℤ) b : ℝ) =
            ((pairWordFullBlock x d u'.val).sum : ℝ) := by
          have h := windowZeroCount_list (pairWordFullBlock x d u'.val) 0 b
          have hlen' : (pairWordFullBlock x d u'.val).length=b := pairWordFullBlock_length x d j'
          rw [List.drop_zero,List.take_of_length_le hlen'.le] at h
          rw [← h]
          simp only [windowZeroCount,gapCount,zero_add,Nat.cast_sum]
          exact Finset.sum_congr rfl fun a ha => by
            exact_mod_cast pairPaddedGap_slice (pairWordGaps x) (u'.val*b) b (Finset.mem_range.mp ha)
        rw [hz]
        apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
        exact_mod_cast hbits.2
      have hreg := (hregular x hx).2.2 u' hlen hex hρ
      rw [hΓ]
      simp only [gaps,block,width,selected,H,Fin.lastCases_castSucc]
      refine ⟨hreg,?_,?_⟩
      · have hB : 2^(pairWordPaddedLogLength x-d) = B := by rw [hT x hx]
        rw [← hB]
        exact hsel.1.symm
      · have hB : 2^(pairWordPaddedLogLength x-d) = B := by rw [hT x hx]
        have heq : pairWordSelectedWidth w₀ d j.val = pairWordSelectedWidth x d j.val := hsel.1
        simpa only [hB, ← heq, he, x] using hsel.2
  have hMn : n≤2*M := (hw w₀ hw₀) ▸ (pairWordMajorityCount_bounds w₀).1
  obtain ⟨x,hx,y,hy,hxy,z,hz,hzx,hzy⟩ := hStage l hl hn hstage C' hC' hcard' hlen'
    gaps width zeros selected good H hDecomp (fun w hw' => hW _ (hInv w hw')) (fun w hw' => hZeros _ (hInv w hw'))
    hwSum hsize hMn hwidthBad hgood hLocal
  refine ⟨pairOrientWord u x,hInv x hx,pairOrientWord u y,hInv y hy,fun he => hxy (hinj he),
    pairOrientWord u z,?_,pairOrientWord_sublist u hzx,pairOrientWord_sublist u hzy⟩
  simpa only [pairOrientWord_length] using hz

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
