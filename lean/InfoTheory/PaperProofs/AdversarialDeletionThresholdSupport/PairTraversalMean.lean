import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairLeaderPlan

/-! Conditional means over the exact uniform skip of a realized leader plan. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- A marked reservation's contribution to the total follower width. -/
def PairTraversalStep.markedReservationWidth : PairTraversalStep → ℕ
  | .single _ => 0
  | .marked g _ => g.sum

private theorem markedReservationWidth_eq (steps : List PairTraversalStep) :
    (steps.map PairTraversalStep.markedReservationWidth).sum =
      (steps.map PairTraversalStep.markedWidth).sum+(steps.map PairTraversalStep.excess).sum := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
    cases step <;> simp [PairTraversalStep.markedReservationWidth,PairTraversalStep.markedWidth,
      PairTraversalStep.excess,ih] <;> omega

private theorem traversalShortfall_sum_le (gaps : List ℕ) {v T : ℕ} {l τ : ℝ}
    (hB : 0 < (gaps.length : ℝ)) (hl : 0 < l) (hτ : 0 < τ)
    (hskip : τ*(gaps.length : ℝ) ≤ (T : ℝ)+1)
    (hcut : ∀ h : ℕ, v<h → h≤gaps.length →
      slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) gaps.length 1 h ≤ (gaps.length : ℝ)/4)
    (hreg : ∀ a N : ℕ, a+N≤gaps.length → ∀ h : ℕ, 0<h → h≤gaps.length →
      |slidingDeficit (fun j => (gaps.getD (a+j) 0 : ℝ)) N 1 h -
        (N : ℝ)/gaps.length*slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) gaps.length 1 h|
          ≤ 13*(gaps.length : ℝ)/l+3*h)
    (steps : List PairTraversalStep) (start : ℕ)
    (hfit : start+T+pairReservedWidth steps≤gaps.length)
    (hwidth : ∀ step ∈ steps, 0<step.excess → v<step.reservedWidth ∧
      (step.reservedWidth : ℝ) ≤ 337*(gaps.length : ℝ)/l) :
    (∑ s ∈ Finset.range (T+1), (pairTraversalShortfall steps (gaps.drop (start+s)) : ℝ)) /
      ((T : ℝ)+1) ≤ (1/4+1361/(τ*l))*((steps.map PairTraversalStep.markedReservationWidth).sum : ℝ) := by
  let D : ℝ := 1/4+1361/(τ*l)
  induction steps generalizing start with
  | nil => simp [pairTraversalShortfall]
  | cons step steps ih =>
    have hwfit : pairReservedWidth (step::steps) = step.reservedWidth+pairReservedWidth steps := by
      rfl
    have htail : start+step.reservedWidth+T+pairReservedWidth steps ≤ gaps.length := by
      rw [hwfit] at hfit
      omega
    have ht := ih (start+step.reservedWidth) htail
      (fun s hs hp => hwidth s (List.mem_cons_of_mem _ hs) hp)
    cases step with
    | single z =>
      have htail' : (∑ s ∈ Finset.range (T+1),
          (pairTraversalShortfall steps (gaps.drop (start+1+s)) : ℝ))/((T : ℝ)+1) ≤
            D*((steps.map PairTraversalStep.markedReservationWidth).sum : ℝ) := ht
      simpa [pairTraversalShortfall,PairTraversalStep.shortfall,PairTraversalStep.reservedWidth,
        PairTraversalStep.markedReservationWidth,List.drop_drop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,D]
        using htail'
    | marked cell hcell =>
      let h := cell.sum
      have hx : 0 < (PairTraversalStep.marked cell hcell).excess := by
        simp [PairTraversalStep.excess, Nat.sub_pos_iff_lt, hcell]
      obtain ⟨hhv,hh⟩ := hwidth (.marked cell hcell) (by simp) hx
      change v<h at hhv
      change (h : ℝ) ≤ 337*(gaps.length : ℝ)/l at hh
      have hhpos : 0 < h := (Nat.zero_le v).trans_lt hhv
      have hfit' : start+(T+h) ≤ gaps.length := by
        change start+h+T+pairReservedWidth steps ≤ gaps.length at htail
        omega
      have hBin : h ≤ gaps.length := by omega
      have hD := (abs_le.mp (hreg start (T+h) hfit' h hhpos hBin)).2
      have hcut' := hcut h hhv hBin
      have hcoef : 0 ≤ (((T+h : ℕ) : ℝ)/(gaps.length : ℝ)) := by positivity
      have hlin : (((T+h : ℕ) : ℝ)/(gaps.length : ℝ))*((gaps.length : ℝ)/4) =
          ((T : ℝ)+h)/4 := by push_cast; field_simp
      have happly := mul_le_mul_of_nonneg_left hcut' hcoef
      rw [hlin] at happly
      have hb : slidingDeficit (fun j => (gaps.getD (start+j) 0 : ℝ)) (T+h) 1 h ≤
          ((T : ℝ)+h)/4+13*(gaps.length : ℝ)/l+3*h := by linarith only [hD,happly]
      have hs := pairReservation_meanShortfall_le gaps hhpos hB hl hτ hskip hh hb
      have ht' : (∑ s ∈ Finset.range (T+1),
          (pairTraversalShortfall steps (gaps.drop (start+h+s)) : ℝ))/((T : ℝ)+1) ≤
            D*((steps.map PairTraversalStep.markedReservationWidth).sum : ℝ) := ht
      simp only [pairTraversalShortfall,PairTraversalStep.shortfall,PairTraversalStep.reservedWidth,
        PairTraversalStep.markedReservationWidth,List.drop_drop,List.map_cons,List.sum_cons,Nat.cast_add]
      rw [Finset.sum_add_distrib,add_div]
      simp only [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at hs ht' ⊢
      dsimp only [D] at ht'
      linarith only [hs,ht']

/-- Conditional expected output length before averaging over the phases and
marks. This is the one-sided length estimate in Lemma 11. -/
theorem pairTraversal_skip_mean_lower (gaps : List ℕ) {v T : ℕ} {l τ : ℝ}
    (hB : 0 < (gaps.length : ℝ)) (hl : 0 < l) (hτ : 0 < τ)
    (hskip : τ*(gaps.length : ℝ) ≤ (T : ℝ)+1)
    (hcut : ∀ h : ℕ, v<h → h≤gaps.length →
      slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) gaps.length 1 h ≤ (gaps.length : ℝ)/4)
    (hreg : ∀ a N : ℕ, a+N≤gaps.length → ∀ h : ℕ, 0<h → h≤gaps.length →
      |slidingDeficit (fun j => (gaps.getD (a+j) 0 : ℝ)) N 1 h -
        (N : ℝ)/gaps.length*slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) gaps.length 1 h|
          ≤ 13*(gaps.length : ℝ)/l+3*h)
    (steps : List PairTraversalStep)
    (hfit : T+pairReservedWidth steps≤gaps.length)
    (hwidth : ∀ step ∈ steps, 0<step.excess → v<step.reservedWidth ∧
      (step.reservedWidth : ℝ) ≤ 337*(gaps.length : ℝ)/l) :
    let D : ℝ := 1/4+1361/(τ*l)
    ((steps.flatMap PairTraversalStep.leaderGaps).length : ℝ) +
      (1-D)*((steps.map PairTraversalStep.excess).sum : ℝ) -
      D*((steps.map PairTraversalStep.markedWidth).sum : ℝ) ≤
    (∑ s ∈ Finset.range (T+1), ((pairTraversal steps (gaps.drop s)).length : ℝ))/((T : ℝ)+1) := by
  have h := traversalShortfall_sum_le gaps hB hl hτ hskip hcut hreg steps 0 (by simpa) hwidth
  simp only [zero_add] at h
  have hsum :
      (∑ s ∈ Finset.range (T+1), ((pairTraversal steps (gaps.drop s)).length : ℝ)) +
      (∑ s ∈ Finset.range (T+1), (pairTraversalShortfall steps (gaps.drop s) : ℝ)) =
        ((T : ℝ)+1)*(pairReservedWidth steps : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range (T+1), (pairReservedWidth steps : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact_mod_cast pairTraversal_length_add_shortfall steps (gaps.drop x)
      _ = _ := by simp [nsmul_eq_mul]
  have hden : 0 < (T : ℝ)+1 := by positivity
  have hmean := congrArg (fun x : ℝ => x/((T : ℝ)+1)) hsum
  rw [add_div,mul_div_cancel_left₀ _ hden.ne'] at hmean
  rw [markedReservationWidth_eq,Nat.cast_add] at h
  rw [pairReservedWidth_eq,Nat.cast_add] at hmean
  dsimp only
  nlinarith only [h,hmean]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
