import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityFull
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairRegularSignature
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairPrefixPlan

/-! Majority orientation and extraction of literal block subwords. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Swap zero and one when the original word has a strict zero majority. -/
def pairMajorityFlag (w : List Bool) : Bool := decide (2*w.count true < w.length)

def pairOrientWord (swap : Bool) (w : List Bool) : List Bool := if swap then w.map Bool.not else w

@[simp] theorem pairOrientWord_length (swap : Bool) (w : List Bool) : (pairOrientWord swap w).length = w.length := by
  cases swap <;> simp [pairOrientWord]

@[simp] theorem pairOrientWord_involutive (swap : Bool) (w : List Bool) :
    pairOrientWord swap (pairOrientWord swap w) = w := by cases swap <;> simp [pairOrientWord,List.map_map,Function.comp_def]

theorem pairOrientWord_sublist (swap : Bool) {a b : List Bool} (h : a.Sublist b) :
    (pairOrientWord swap a).Sublist (pairOrientWord swap b) := by
  cases swap
  · exact h
  · exact h.map Bool.not

theorem pairCountBits (w : List Bool) : w.count false+w.count true=w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp at ih ⊢ <;> omega

private theorem pairCountOnes_swap (w : List Bool) : (w.map Bool.not).count true=w.count false := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih]

theorem pairOrientWord_majority (w : List Bool) :
    w.length ≤ 2*(pairOrientWord (pairMajorityFlag w) w).count true := by
  by_cases h : 2*w.count true < w.length
  · simp [pairOrientWord,pairMajorityFlag,h,pairCountOnes_swap]
    have hh := pairCountBits w
    omega
  · simp [pairOrientWord,pairMajorityFlag,h]
    omega

/-- Leading zero count and the consecutive zero-runs after each one. -/
def pairParseUnits : List Bool → ℕ × List ℕ
  | [] => (0,[])
  | false::w => let (lead,gaps) := pairParseUnits w; (lead+1,gaps)
  | true::w => let (lead,gaps) := pairParseUnits w; (0,lead::gaps)

/-- Parsing is the exact inverse of the literal unit-gap word encoding. -/
theorem pairParseUnits_expand (w : List Bool) :
    w = List.replicate (pairParseUnits w).1 false ++ unitGapWord false (pairParseUnits w).2 := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h <;> simp only [pairParseUnits]
    · calc
        false::w = false::(List.replicate (pairParseUnits w).1 false ++ unitGapWord false (pairParseUnits w).2) :=
          congrArg (List.cons false) ih
        _ = _ := by rw [List.replicate_succ,List.cons_append]
    · calc
        true::w = true::(List.replicate (pairParseUnits w).1 false ++ unitGapWord false (pairParseUnits w).2) :=
          congrArg (List.cons true) ih
        _ = _ := by simp [unitGapWord]

theorem pairParseUnits_counts (w : List Bool) :
    (pairParseUnits w).2.length = w.count true ∧
    (pairParseUnits w).1+(pairParseUnits w).2.sum = w.count false := by
  have hh := congrArg (List.count true) (pairParseUnits_expand w)
  have hg := congrArg (List.count false) (pairParseUnits_expand w)
  simp [List.count_append,List.count_replicate] at hh hg
  exact ⟨hh.symm,hg.symm⟩

/-- Padded gap array with zero mass outside the actual units. -/
def pairPaddedGap (gaps : List ℕ) (i : ℤ) : ℕ := if 0 ≤ i then gaps.getD i.toNat 0 else 0

theorem pairPaddedGap_count (gaps : List ℕ) {P : ℕ} (hP : gaps.length≤P) :
    gapCount (pairPaddedGap gaps) 0 P = gaps.sum := by
  have h := windowZeroCount_list gaps 0 P
  rw [List.drop_zero,List.take_of_length_le hP] at h
  unfold gapCount pairPaddedGap
  simp only [zero_add,Int.natCast_nonneg,if_pos,Int.toNat_natCast]
  unfold windowZeroCount at h
  simp only [zero_add,← Nat.cast_sum] at h
  exact Nat.cast_injective h

theorem pairPadExtent_bounds (M : ℕ) (hM : 0<M) :
    M ≤ 2^Nat.clog 2 M ∧ 2^Nat.clog 2 M < 2*M := by
  refine ⟨Nat.le_pow_clog (by decide) M,?_⟩
  by_cases h : M=1
  · simp [h]
  · have h' : 1<M := by omega
    have hm := Nat.pow_pred_clog_lt_self 2 h'
    change 2^(Nat.clog 2 M-1) < M at hm
    have hplus : Nat.clog 2 M-1+1=Nat.clog 2 M := by have := Nat.clog_pos (by decide : 1<2) h'; omega
    calc
      _ = 2^(Nat.clog 2 M-1)*2 := (congrArg (fun k : ℕ => 2^k) hplus.symm).trans (pow_succ _ _)
      _ < _ := by omega

/-- The actual words in successive complete blocks followed by the remainder
concatenate to the original gap list. -/
theorem pairWord_gapBlocks_flatten (gaps : List ℕ) (B : ℕ) (hB : 0 < B) :
    (List.ofFn fun i : Fin (gaps.length/B) => (gaps.drop (i.val*B)).take B).flatten ++
      gaps.drop ((gaps.length/B)*B) = gaps := by
  have hb (n : ℕ) : (List.ofFn fun i : Fin n => (gaps.drop (i.val*B)).take B).flatten = gaps.take (n*B) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Fin.val_castSucc,Fin.val_last]
      rw [ih,Nat.succ_mul,List.take_add]
  rw [hb,List.take_append_drop]

/-- Gap entries in a complete unpadded block agree with the corresponding
segment of the padded array. -/
theorem pairPaddedGap_slice (gaps : List ℕ) (a B : ℕ) {j : ℕ} (hj : j<B) :
    pairPaddedGap gaps ((a : ℤ)+(j : ℤ)) = ((gaps.drop a).take B).getD j 0 := by
  unfold pairPaddedGap
  simp only [Int.natCast_nonneg,add_nonneg,if_pos,← Int.natCast_add,Int.toNat_natCast]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj,List.getElem?_drop]

private theorem pairWord_window_congr {g f : ℕ → ℝ} {a N B : ℕ}
    (h : ∀ i<B, g i=f i) (hN : a+N≤B) : windowZeroCount g a N = windowZeroCount f a N := by
  unfold windowZeroCount
  apply Finset.sum_congr rfl
  intro i hi
  exact h _ (by have := Finset.mem_range.mp hi; omega)

private theorem pairWord_deficit_congr {g f : ℕ → ℝ} {a N B : ℕ}
    (h : ∀ i<B, g i=f i) (hN : a+N≤B) (c : ℝ) (w : ℕ) :
    slidingDeficit (fun i => g (a+i)) N c w = slidingDeficit (fun i => f (a+i)) N c w := by
  unfold slidingDeficit
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have he : windowZeroCount (fun j => g (a+j)) i w = windowZeroCount (fun j => f (a+j)) i w := by
    unfold windowZeroCount
    refine Finset.sum_congr rfl fun j hj => ?_
    exact h _ (by have := Finset.mem_range.mp hj; omega)
  rw [he]

/-- Propagate both real regularity estimates from the padded law to a
complete actual block subword, with its exact recorded density. -/
theorem pairWordBlock_localEstimate (gaps : List ℕ) {a B l : ℕ} (hB : a+B≤gaps.length)
    (Γ : Set ℝ) (ρ : ℝ)
    (hρ : ρ = (gapCount (pairPaddedGap gaps) (a : ℤ) B : ℝ)/(B : ℝ))
    (hZ : ∀ start N, start+N≤B →
      |windowZeroCount (fun j => (pairPaddedGap gaps ((a : ℤ)+(j : ℤ)) : ℝ)) start N-ρ*(N : ℝ)| ≤ 7*(B : ℝ)/l)
    (hF : ∀ start N, start+N≤B → ∀ c ∈ Γ, ∀ h, 0<h → h≤B →
      |slidingDeficit (fun j => (pairPaddedGap gaps ((a : ℤ)+((start+j : ℕ) : ℤ)) : ℝ)) N c h -
        (N : ℝ)/(B : ℝ)*slidingDeficit (fun j => (pairPaddedGap gaps ((a : ℤ)+(j : ℤ)) : ℝ)) B c h| ≤
          (5*c+8)*(B : ℝ)/l+3*c*h) :
    let piece := (gaps.drop a).take B
    pairBlockDensity (fun j => (piece.getD j 0 : ℝ)) B = ρ ∧ PairBlockLocalEstimates piece l Γ := by
  let g (j : ℕ) := (pairPaddedGap gaps ((a : ℤ)+(j : ℤ)) : ℝ)
  let p := (gaps.drop a).take B
  let f (j : ℕ) := (p.getD j 0 : ℝ)
  have hlen : p.length=B := by dsimp [p]; rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  have hEq (j : ℕ) (hj : j<B) : g j=f j := by dsimp [g,f,p]; exact_mod_cast pairPaddedGap_slice gaps a B hj
  have hD : pairBlockDensity f B = ρ := by
    unfold pairBlockDensity
    rw [← pairWord_window_congr hEq (by simp)]
    rw [hρ]
    simp [windowZeroCount,gapCount,g,Nat.cast_sum]
  refine ⟨hD,?_⟩
  unfold PairBlockLocalEstimates
  change (∀ start N, start+N≤p.length → |windowZeroCount f start N-pairBlockDensity f p.length*(N : ℝ)| ≤ _) ∧ _
  rw [hlen]
  constructor
  · intro start N hs
    rw [← pairWord_window_congr hEq hs,hD]
    exact hZ start N hs
  · intro start N hs c hc h hpos hh
    change |slidingDeficit (fun j => f (start+j)) N c h-(N : ℝ)/(B : ℝ)*slidingDeficit f B c h| ≤ _
    have h₀ := pairWord_deficit_congr hEq (a:=0) (N:=B) (by simp) c h
    simp only [zero_add] at h₀
    rw [← pairWord_deficit_congr hEq hs c h,← h₀]
    exact hF start N hs c hc h hpos hh

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
