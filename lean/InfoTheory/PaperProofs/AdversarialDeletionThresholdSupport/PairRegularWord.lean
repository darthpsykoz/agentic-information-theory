import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairWordBlocks
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairThresholdStages

/-! Realizing regularity on the actual words before grouping by signature. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The majority-normalized gap list of an actual binary word. -/
def pairWordGaps (w : List Bool) : List ℕ := (pairParseUnits (pairOrientWord (pairMajorityFlag w) w)).2

def pairWordLeadingZeros (w : List Bool) : ℕ := (pairParseUnits (pairOrientWord (pairMajorityFlag w) w)).1

/-- Number of units in the majority-normalized word. -/
def pairWordMajorityCount (w : List Bool) : ℕ := (pairWordGaps w).length

def pairWordPaddedLogLength (w : List Bool) : ℕ := Nat.clog 2 (pairWordMajorityCount w)

/-- Literal full block at an admissible dyadic depth. -/
def pairWordFullBlock (w : List Bool) (d i : ℕ) : List ℕ :=
  let B := 2^(pairWordPaddedLogLength w-d)
  ((pairWordGaps w).drop (i*B)).take B

/-- The untouched final unit interval of a word, possibly empty. -/
def pairWordRemainder (w : List Bool) (d : ℕ) : List ℕ :=
  let B := 2^(pairWordPaddedLogLength w-d)
  (pairWordGaps w).drop ((pairWordMajorityCount w/B)*B)

theorem pairWordMajorityCount_bounds (w : List Bool) :
    w.length ≤ 2*pairWordMajorityCount w ∧ pairWordMajorityCount w≤w.length := by
  have h := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w) w)).1
  change pairWordMajorityCount w = (pairOrientWord (pairMajorityFlag w) w).count true at h
  refine ⟨h ▸ pairOrientWord_majority w,?_⟩
  have hcount := pairCountBits (pairOrientWord (pairMajorityFlag w) w)
  rw [pairOrientWord_length,← h] at hcount
  omega

theorem pairWord_paddedGapCount_le (w : List Bool) :
    gapCount (pairPaddedGap (pairWordGaps w)) 0 (2^pairWordPaddedLogLength w) ≤ 2^pairWordPaddedLogLength w := by
  have hM : pairWordMajorityCount w ≤ 2^pairWordPaddedLogLength w := Nat.le_pow_clog (by decide) _
  have hG : (pairWordGaps w).length ≤ 2^pairWordPaddedLogLength w := hM
  rw [pairPaddedGap_count _ hG]
  have hZ := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w) w)).2
  have hcount := pairCountBits (pairOrientWord (pairMajorityFlag w) w)
  have hM' := (pairWordMajorityCount_bounds w).1
  have hM'' := (pairParseUnits_counts (pairOrientWord (pairMajorityFlag w) w)).1
  change pairWordMajorityCount w = (pairOrientWord (pairMajorityFlag w) w).count true at hM''
  change (pairParseUnits (pairOrientWord (pairMajorityFlag w) w)).1+(pairWordGaps w).sum = _ at hZ
  rw [pairOrientWord_length,← hM''] at hcount
  omega

/-- Every sufficiently long actual word has a regular signature depth;
the padded unit array is the one obtained by the manuscript's majority
orientation and subsequent gap parsing. -/
theorem pairWord_exists_regular_depth (l : ℕ) (hl : 2≤l) :
    ∃ n₀ : ℕ, ∀ w : List Bool, n₀≤w.length →
      let T := pairWordPaddedLogLength w
      let g := pairPaddedGap (pairWordGaps w)
      let Γ := pairThresholdRationals l
      let hΓ := pairThresholdRationals_pos l
      let cfg := regularityCoordinate T l Γ hΓ
      let hL := regularityCoordinate_last_le T l Γ hΓ
      ∃ s ∈ Finset.Icc 1 (regularityDepthBudget l (2^T)+1),
        let d := s*l
        let B : ℕ := 2^(T-d)
        let exceptional := regularityDyadicExceptionalBlock g cfg hL T d l
        d+l≤T ∧ l≤B ∧ regularityParentMass exceptional*((2^T : ℕ) : ℝ) ≤ ((2^T : ℕ) : ℝ)/(l : ℝ) ∧
        (∀ i : Fin (2^d), (i.val+1)*B≤pairWordMajorityCount w → ¬ exceptional i →
          regularityDyadicDensity g T d i ≤ 2 →
          PairBlockLocalEstimates (pairWordFullBlock w d i.val) l (pairThresholdReals l)) := by
  let Γ := pairThresholdRationals l
  let hΓ := pairThresholdRationals_pos l
  obtain ⟨T₀,hT₀⟩ := pair_allSubinterval_regularity l hl Γ hΓ (pairThresholdRationals_card l)
  refine ⟨2*2^T₀,?_⟩
  intro w hw
  dsimp only
  let T := pairWordPaddedLogLength w
  let g := pairPaddedGap (pairWordGaps w)
  have hT : T₀ ≤ T := by
    have hM := (pairWordMajorityCount_bounds w).1
    have h₂ : 2^T₀ ≤ pairWordMajorityCount w := by omega
    exact (Nat.clog_pow _ _ (by decide : 1<2)).symm.trans_le (Nat.clog_mono_right 2 h₂)
  obtain ⟨s,hs,hd,hbad,hgood⟩ := hT₀ T hT g (pairWord_paddedGapCount_le w)
  let d := s*l
  let B : ℕ := 2^(T-d)
  have hB : l≤B := (Nat.le_of_lt (Nat.lt_pow_self (n:=l) (by decide : 1<2))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨s,hs,hd,hB,hbad,?_⟩
  intro i hi hN hρ
  obtain ⟨hZ,hF⟩ := hgood i hN hρ
  let a := i.val*B
  have hlast : a+B≤pairWordMajorityCount w := by simpa only [a,Nat.add_mul,Nat.one_mul] using hi
  have h := pairWordBlock_localEstimate (pairWordGaps w) (a:=a) (B:=B) (l:=l) hlast
    (pairThresholdReals l) (regularityDyadicDensity g T d i) rfl hZ (by
      intro start N hN c hc width hwidth hwidthB
      obtain ⟨q,hq,rfl⟩ := hc
      exact hF start N hN q hq width hwidth hwidthB)
  exact h.2

/-- Number of complete unpadded blocks at the selected depth. -/
def pairWordCompleteBlockCount (w : List Bool) (d : ℕ) : ℕ :=
  pairWordMajorityCount w/2^(pairWordPaddedLogLength w-d)

/-- Complete block width, or the actual size of the remainder in the final slot. -/
def pairWordBlockWidth (w : List Bool) (d : ℕ) (i : Fin (pairWordCompleteBlockCount w d+1)) : ℕ :=
  let B := 2^(pairWordPaddedLogLength w-d)
  Fin.lastCases (pairWordMajorityCount w%B) (fun _ => B) i

/-- Complete block gap list or the actual final remainder. -/
def pairWordBlockGaps (w : List Bool) (d : ℕ) (i : Fin (pairWordCompleteBlockCount w d+1)) : List ℕ :=
  Fin.lastCases (pairWordRemainder w d) (fun j => pairWordFullBlock w d j.val) i

theorem pairWordFullBlock_length (w : List Bool) (d : ℕ) (i : Fin (pairWordCompleteBlockCount w d)) :
    (pairWordFullBlock w d i.val).length=2^(pairWordPaddedLogLength w-d) := by
  let B := 2^(pairWordPaddedLogLength w-d)
  have hi : (i.val+1)*B ≤ pairWordMajorityCount w :=
    (Nat.mul_le_mul_right B i.isLt).trans (Nat.div_mul_le_self _ _)
  have hi' : i.val*B+B≤pairWordMajorityCount w := by simpa only [Nat.add_mul,Nat.one_mul] using hi
  change ((pairWordGaps w).drop (i.val*B) |>.take B).length=B
  rw [List.length_take,List.length_drop]
  change min B (pairWordMajorityCount w-i.val*B) = B
  exact min_eq_left (by omega)

theorem pairWordBlockGaps_length (w : List Bool) (d : ℕ) (i : Fin (pairWordCompleteBlockCount w d+1)) :
    (pairWordBlockGaps w d i).length = pairWordBlockWidth w d i := by
  unfold pairWordBlockGaps pairWordBlockWidth
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,pairWordRemainder,List.length_drop]
    have h := Nat.mod_add_div (pairWordMajorityCount w) (2^(pairWordPaddedLogLength w-d))
    rw [Nat.mul_comm] at h
    change pairWordMajorityCount w-pairWordMajorityCount w/2^(pairWordPaddedLogLength w-d)*2^(pairWordPaddedLogLength w-d) = _
    omega
  · simpa only [Fin.lastCases_castSucc] using pairWordFullBlock_length w d j

private theorem pairUnitGapWord_flatten (xs : List (List ℕ)) :
    unitGapWord false xs.flatten = (xs.map (unitGapWord false)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,List.map_cons]
    rw [← ih]
    simp [unitGapWord]

/-- The complete blocks partition all units, including the remainder. -/
theorem pairWordBlockGaps_flatten (w : List Bool) (d : ℕ) :
    (List.ofFn (pairWordBlockGaps w d)).flatten = pairWordGaps w := by
  let B := 2^(pairWordPaddedLogLength w-d)
  have h := pairWord_gapBlocks_flatten (pairWordGaps w) B (by positivity)
  rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
  simp only [pairWordBlockGaps,Fin.lastCases_castSucc,Fin.lastCases_last,List.flatten_cons,List.flatten_nil,List.append_nil]
  exact h

/-- All full block words and the remainder concatenate to the normalized
word after its exact leading zero run. -/
theorem pairWordBlockGaps_expand (w : List Bool) (d : ℕ) :
    pairOrientWord (pairMajorityFlag w) w = List.replicate (pairWordLeadingZeros w) false ++
      (List.ofFn fun i => unitGapWord false (pairWordBlockGaps w d i)).flatten := by
  have hMap := List.map_ofFn (f:=pairWordBlockGaps w d) (g:=unitGapWord false)
  change (List.ofFn (pairWordBlockGaps w d)).map (unitGapWord false) =
    (List.ofFn fun i => unitGapWord false (pairWordBlockGaps w d i)) at hMap
  rw [← hMap,← pairUnitGapWord_flatten,pairWordBlockGaps_flatten]
  exact pairParseUnits_expand (pairOrientWord (pairMajorityFlag w) w)

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
