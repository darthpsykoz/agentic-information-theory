import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import Mathlib.Data.List.GetD

/-! Unit-gap words and the finite traversals in the two-ended deletion bound. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Expand the gaps in traversal order. When reading backwards, each unit
consists of its zeros followed by its one. -/
def unitGapWord (backward : Bool) (gaps : List ℕ) : List Bool :=
  gaps.flatMap fun z => if backward then List.replicate z false ++ [true]
    else true :: List.replicate z false

@[simp] private theorem unitGapWord_append (backward : Bool) (a b : List ℕ) :
    unitGapWord backward (a ++ b) = unitGapWord backward a ++ unitGapWord backward b := by
  simp [unitGapWord]

@[simp] theorem unitGapWord_count_one (backward : Bool) (gaps : List ℕ) :
    (unitGapWord backward gaps).count true = gaps.length := by
  induction gaps with
  | nil => rfl
  | cons z gaps ih =>
    cases backward <;> simp [unitGapWord, List.count_replicate] at ih ⊢ <;> omega

@[simp] theorem unitGapWord_count_zero (backward : Bool) (gaps : List ℕ) :
    (unitGapWord backward gaps).count false = gaps.sum := by
  induction gaps with
  | nil => rfl
  | cons z gaps ih =>
    cases backward <;> simp [unitGapWord] at ih ⊢ <;> omega

private theorem unitGapWord_backward (gaps : List ℕ) :
    unitGapWord true gaps.reverse = (unitGapWord false gaps).reverse := by
  simp [unitGapWord, List.reverse_flatMap, Function.comp_def]

/-- Matching zeros when both words have an excess, and ones otherwise, keeps
the cell width and the common excess. This is the finite witness in Lemma 10. -/
theorem pairDirectCell_subsequence (first second : List ℕ)
    (hwidth : first.length = second.length) :
    ∃ output : List Bool,
      output <+ unitGapWord false first ∧ output <+ unitGapWord false second ∧
      output.length = first.length + min (first.sum - first.length) (second.sum - second.length) := by
  by_cases h : first.length < first.sum ∧ second.length < second.sum
  · refine ⟨List.replicate (min first.sum second.sum) false, ?_, ?_, ?_⟩
    · simp [List.replicate_sublist_iff]
    · simp [List.replicate_sublist_iff]
    · rw [List.length_replicate]
      obtain ⟨h₁, h₂⟩ := h
      omega
  · refine ⟨List.replicate first.length true, ?_, ?_, ?_⟩
    · simp [List.replicate_sublist_iff]
    · simp [List.replicate_sublist_iff, hwidth]
    · rw [List.length_replicate]
      omega

/-- A leader step matches one unmarked unit or a marked cell of positive excess. -/
inductive PairTraversalStep where
  | single (gap : ℕ)
  | marked (gaps : List ℕ) (positiveExcess : gaps.length < gaps.sum)

namespace PairTraversalStep

def leaderGaps : PairTraversalStep → List ℕ
  | .single gap => [gap]
  | .marked gaps _ => gaps

/-- The follower reserves one unit for an unmarked unit and v + e = z(C)
units for a marked cell. -/
def reservedWidth : PairTraversalStep → ℕ
  | .single _ => 1
  | .marked gaps _ => gaps.sum

def excess : PairTraversalStep → ℕ
  | .single _ => 0
  | .marked gaps _ => gaps.sum - gaps.length

private def output (step : PairTraversalStep) (follower : List ℕ) : List Bool :=
  match step with
  | .single _ => [true]
  | .marked gaps _ => List.replicate (min gaps.sum (follower.take gaps.sum).sum) false

/-- Missing zeros in one follower reservation. -/
def shortfall (step : PairTraversalStep) (follower : List ℕ) : ℕ :=
  match step with
  | .single _ => 0
  | .marked gaps _ => gaps.sum - (follower.take gaps.sum).sum

private theorem reservedWidth_eq (step : PairTraversalStep) :
    step.reservedWidth = step.leaderGaps.length + step.excess := by
  cases step <;> simp [reservedWidth, leaderGaps, excess] <;> omega

private theorem output_sublist_leader (backward : Bool) (step : PairTraversalStep)
    (follower : List ℕ) :
    step.output follower <+ unitGapWord backward step.leaderGaps := by
  cases step with
  | single z =>
    simpa [output, leaderGaps] using (List.replicate_sublist_iff (n := 1)
      (a := true) (l := unitGapWord backward [z])).mpr (by simp)
  | marked gaps hz =>
    simp [output, leaderGaps, List.replicate_sublist_iff]

private theorem output_sublist_follower (backward : Bool) (step : PairTraversalStep)
    (follower : List ℕ) (h : step.reservedWidth ≤ follower.length) :
    step.output follower <+ unitGapWord backward (follower.take step.reservedWidth) := by
  cases step with
  | single z =>
    have h' : 1 ≤ follower.length := h
    simpa [output, reservedWidth] using (List.replicate_sublist_iff (n := 1)
      (a := true) (l := unitGapWord backward (follower.take 1))).mpr
        (by simpa [List.length_take, Nat.min_eq_left h'])
  | marked gaps hz =>
    simp [output, reservedWidth, List.replicate_sublist_iff]

private theorem output_length_add_shortfall (step : PairTraversalStep) (follower : List ℕ) :
    (step.output follower).length + step.shortfall follower = step.reservedWidth := by
  cases step <;> simp [output, shortfall, reservedWidth] <;> omega

end PairTraversalStep

/-- Total width used by the follower before counting the initial skip. -/
def pairReservedWidth (steps : List PairTraversalStep) : ℕ :=
  (steps.map PairTraversalStep.reservedWidth).sum

/-- Output of a traversal with the follower supplied in reading order after
the initial skip. -/
def pairTraversal : List PairTraversalStep → List ℕ → List Bool
  | [], _ => []
  | step :: steps, follower =>
    step.output follower ++ pairTraversal steps (follower.drop step.reservedWidth)

/-- Sum of the shortages of zeros in the reservations. -/
def pairTraversalShortfall : List PairTraversalStep → List ℕ → ℕ
  | [], _ => 0
  | step :: steps, follower =>
    step.shortfall follower + pairTraversalShortfall steps (follower.drop step.reservedWidth)

/-- The follower uses as many units as the leader plus the marked cells' total
excess. This budget is independent of the follower's gaps. -/
theorem pairReservedWidth_eq (steps : List PairTraversalStep) :
    pairReservedWidth steps = (steps.flatMap PairTraversalStep.leaderGaps).length +
      (steps.map PairTraversalStep.excess).sum := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
    simp only [pairReservedWidth, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    rw [step.reservedWidth_eq, ih]
    omega

/-- The realized output length plus its shortfalls equals the follower's used
width excluding the skip. -/
theorem pairTraversal_length_add_shortfall (steps : List PairTraversalStep) (follower : List ℕ) :
    (pairTraversal steps follower).length + pairTraversalShortfall steps follower =
      pairReservedWidth steps := by
  induction steps generalizing follower with
  | nil => rfl
  | cons step steps ih =>
    simp only [pairTraversal, pairTraversalShortfall, List.length_append]
    change _ = step.reservedWidth + pairReservedWidth steps
    have h₁ := step.output_length_add_shortfall follower
    have h₂ := ih (follower.drop step.reservedWidth)
    omega

private theorem pairTraversal_sublist_leader (backward : Bool) (steps : List PairTraversalStep)
    (follower : List ℕ) :
    pairTraversal steps follower <+ unitGapWord backward (steps.flatMap PairTraversalStep.leaderGaps) := by
  induction steps generalizing follower with
  | nil => exact List.nil_sublist _
  | cons step steps ih =>
    simpa only [pairTraversal, List.flatMap_cons, unitGapWord_append] using
      (step.output_sublist_leader backward follower).append (ih _)

private theorem pairTraversal_sublist_follower (backward : Bool) (steps : List PairTraversalStep)
    (follower : List ℕ) (h : pairReservedWidth steps ≤ follower.length) :
    pairTraversal steps follower <+ unitGapWord backward (follower.take (pairReservedWidth steps)) := by
  induction steps generalizing follower with
  | nil => exact List.nil_sublist _
  | cons step steps ih =>
    change step.reservedWidth + pairReservedWidth steps ≤ follower.length at h
    have h' : pairReservedWidth steps ≤ (follower.drop step.reservedWidth).length := by
      simp only [List.length_drop]
      omega
    change _ <+ unitGapWord backward (follower.take (step.reservedWidth + pairReservedWidth steps))
    rw [List.take_add, unitGapWord_append]
    exact (step.output_sublist_follower backward follower (by omega)).append (ih _ h')

private theorem pairTraversal_sublist_follower_skip (backward : Bool) (steps : List PairTraversalStep)
    (follower : List ℕ) (skip : ℕ) (h : skip + pairReservedWidth steps ≤ follower.length) :
    pairTraversal steps (follower.drop skip) <+
      unitGapWord backward (follower.take (skip + pairReservedWidth steps)) := by
  rw [List.take_add, unitGapWord_append]
  refine List.sublist_append_of_sublist_right (pairTraversal_sublist_follower _ _ _ ?_)
  simp only [List.length_drop]
  omega

private theorem append_sublist_unitGapWord_of_widths (gaps : List ℕ) {left right : List Bool}
    {a b : ℕ} (hw : a + b ≤ gaps.length)
    (hl : left <+ unitGapWord false (gaps.take a))
    (hr : right <+ unitGapWord true (gaps.reverse.take b)) :
    left ++ right.reverse <+ unitGapWord false gaps := by
  rw [List.take_reverse, unitGapWord_backward] at hr
  have hr' : right.reverse <+ unitGapWord false (gaps.drop (gaps.length - b)) := by
    simpa only [List.reverse_reverse] using hr.reverse
  have heq : (gaps.take (gaps.length - b)).take a = gaps.take a := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hl' : left <+ unitGapWord false (gaps.take (gaps.length - b)) := by
    have h := List.take_append_drop a (gaps.take (gaps.length - b))
    rw [heq] at h
    rw [← h, unitGapWord_append]
    exact List.sublist_append_of_sublist_left hl
  have hh := hl'.append hr'
  simpa only [← unitGapWord_append, List.take_append_drop] using hh

/-- The realized left and right traversals of Lemma 11 concatenate to a
common subsequence whenever their prefix and suffix budgets fit in each
word. The right traversal uses the second word as leader. -/
theorem pairTwoEnded_commonSubsequence (first second : List ℕ)
    (leftSteps rightSteps : List PairTraversalStep) (leftSkip rightSkip a b : ℕ)
    (hl : leftSteps.flatMap PairTraversalStep.leaderGaps = first.take a)
    (hr : rightSteps.flatMap PairTraversalStep.leaderGaps = second.reverse.take b)
    (hfirst : a + (rightSkip + pairReservedWidth rightSteps) ≤ first.length)
    (hsecond : (leftSkip + pairReservedWidth leftSteps) + b ≤ second.length) :
    let left := pairTraversal leftSteps (second.drop leftSkip)
    let right := pairTraversal rightSteps (first.reverse.drop rightSkip)
    (left ++ right.reverse <+ unitGapWord false first) ∧
      (left ++ right.reverse <+ unitGapWord false second) ∧
      (left ++ right.reverse).length +
        (pairTraversalShortfall leftSteps (second.drop leftSkip) +
          pairTraversalShortfall rightSteps (first.reverse.drop rightSkip)) =
        a + b + (leftSteps.map PairTraversalStep.excess).sum +
          (rightSteps.map PairTraversalStep.excess).sum := by
  dsimp only
  have lLeader := pairTraversal_sublist_leader false leftSteps (second.drop leftSkip)
  have rLeader := pairTraversal_sublist_leader true rightSteps (first.reverse.drop rightSkip)
  rw [hl] at lLeader
  rw [hr] at rLeader
  have lFollower := pairTraversal_sublist_follower_skip false leftSteps second leftSkip (by omega)
  have rFollower := pairTraversal_sublist_follower_skip true rightSteps first.reverse rightSkip
    (by rw [List.length_reverse]; omega)
  refine ⟨append_sublist_unitGapWord_of_widths first hfirst lLeader rFollower,
    append_sublist_unitGapWord_of_widths second hsecond lFollower rLeader, ?_⟩
  have lLen := pairTraversal_length_add_shortfall leftSteps (second.drop leftSkip)
  have rLen := pairTraversal_length_add_shortfall rightSteps (first.reverse.drop rightSkip)
  rw [pairReservedWidth_eq, hl, List.length_take, Nat.min_eq_left (by omega)] at lLen
  rw [pairReservedWidth_eq, hr, List.length_take, List.length_reverse, Nat.min_eq_left (by omega)] at rLen
  simp only [List.length_append, List.length_reverse]
  omega

private theorem sum_take_eq_sum_getD (gaps : List ℕ) (width : ℕ) :
    (gaps.take width).sum = ∑ i ∈ Finset.range width, gaps.getD i 0 := by
  induction width generalizing gaps with
  | zero => simp
  | succ width ih =>
    cases gaps with
    | nil => simp
    | cons z gaps =>
      rw [Finset.sum_range_succ']
      simp [List.getD_eq_getElem?_getD, ih, Nat.add_comm]

/-- A sliding-window zero count is the sum of the selected gaps. -/
theorem windowZeroCount_list (gaps : List ℕ) (start width : ℕ) :
    windowZeroCount (fun i => (gaps.getD i 0 : ℝ)) start width =
      (((gaps.drop start).take width).sum : ℝ) := by
  rw [sum_take_eq_sum_getD, Nat.cast_sum, windowZeroCount]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The T + 1 skip values exhaust all windows of the reservation width in
the corresponding interval. Their mean shortfall is the scaled sliding
deficit of that interval. Gaps are extended by zero past the list. -/
theorem pairReservation_meanShortfall (gaps : List ℕ) {start width T : ℕ}
    (hw : 0 < width) :
    ((∑ s ∈ Finset.range (T + 1),
      ((width - ((gaps.drop (start + s)).take width).sum : ℕ) : ℝ)) / (T + 1)) =
      (width : ℝ) * slidingDeficit (fun i => (gaps.getD (start + i) 0 : ℝ))
        (T + width) 1 width / (T + 1) := by
  have hw' : 0 < (width : ℝ) := by exact_mod_cast hw
  rw [slidingDeficit_eq_total _ _ _ hw, mul_div_cancel₀ _ hw'.ne',
    show T + width + 1 - width = T + 1 by omega]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcount : windowZeroCount (fun i => (gaps.getD (start + i) 0 : ℝ)) s width =
      (((gaps.drop (start + s)).take width).sum : ℕ) := by
    rw [← windowZeroCount_list gaps (start + s) width]
    simp only [windowZeroCount, Nat.add_assoc]
  rw [one_mul, hcount]
  by_cases h : ((gaps.drop (start + s)).take width).sum ≤ width
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have h' : width ≤ ((gaps.drop (start + s)).take width).sum := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h'))]

/-- The per-reservation shortfall bound of Lemma 11 with the printed
constant. The input is the regularity estimate at this reservation's width. -/
theorem pairReservation_meanShortfall_le (gaps : List ℕ) {start width T : ℕ}
    (hw : 0 < width) {B l τ : ℝ} (hB : 0 < B) (hl : 0 < l) (hτ : 0 < τ)
    (hskip : τ * B ≤ (T : ℝ) + 1) (hwidth : (width : ℝ) ≤ 337 * B / l)
    (hreg : slidingDeficit (fun i => (gaps.getD (start + i) 0 : ℝ)) (T + width) 1 width ≤
      ((T : ℝ) + width) / 4 + 13 * B / l + 3 * width) :
    ((∑ s ∈ Finset.range (T + 1),
      ((width - ((gaps.drop (start + s)).take width).sum : ℕ) : ℝ)) / (T + 1)) ≤
      (1 / 4 + 1361 / (τ * l)) * width := by
  rw [pairReservation_meanShortfall gaps hw, mul_div_assoc, mul_comm (width : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg width)
  have hden : 0 < (T : ℝ) + 1 := by positivity
  have hpos : 0 ≤ 1361 * B / l := by positivity
  have hbound : slidingDeficit (fun i => (gaps.getD (start + i) 0 : ℝ)) (T + width) 1 width ≤
      ((T : ℝ) + 1) / 4 + 1361 * B / l := by
    rw [mul_div_assoc] at hreg hwidth ⊢
    linarith only [hreg, hwidth, div_nonneg hB.le hl.le]
  calc
    _ ≤ (((T : ℝ) + 1) / 4 + 1361 * B / l) / (T + 1) :=
      div_le_div_of_nonneg_right hbound hden.le
    _ = 1 / 4 + (1361 * B / l) / (T + 1) := by field_simp [hden.ne']
    _ ≤ 1 / 4 + (1361 * B / l) / (τ * B) :=
      add_le_add_right (div_le_div_of_nonneg_left hpos (mul_pos hτ hB) hskip) _
    _ = 1 / 4 + 1361 / (τ * l) := by
      field_simp [hτ.ne', hl.ne', hB.ne'] <;> ring

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
