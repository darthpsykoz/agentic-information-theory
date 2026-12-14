import InfoTheory.Bridge.ChannelCoding

/-! Finite-alphabet partition converse, with information measured in bits. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open InfoTheory.Bridge
open scoped BigOperators

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Shannon capacity with the input law supported on the specified partition cell. -/
noncomputable def cellCapacity (W : DMC X Y) (label : X → I) (i : I) : ℝ :=
  sSup {a : ℝ | ∃ P : ProbDist X, (∀ x, label x ≠ i → P.pmf x = 0) ∧
    a = W.mutualInfo P}

private noncomputable def conditionalInput (P : ProbDist X) (label : X → I) (i : I) :
    ProbDist X := by
  classical
  let w := (P.map label).pmf i
  exact if h : 0 < w then
    { pmf := fun x => if label x = i then P.pmf x / w else 0
      nonneg := fun x => by split_ifs; exact div_nonneg (P.nonneg x) h.le; exact le_rfl
      sum_one := by
        have he : (∑ x, if label x = i then P.pmf x / w else 0) =
            (∑ x, if label x = i then P.pmf x else 0) / w := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [he]
        change w / w = 1
        exact div_self h.ne' }
  else P

open Classical in
private theorem conditionalInput_eq (P : ProbDist X) (label : X → I) (i : I)
    (hi : 0 < (P.map label).pmf i) (x : X) :
    (conditionalInput P label i).pmf x =
      if label x = i then P.pmf x / (P.map label).pmf i else 0 := by
  classical
  unfold conditionalInput
  rw [dite_eq_left hi]

private theorem input_decomposes (P : ProbDist X) (label : X → I) (x : X) :
    (∑ i, (P.map label).pmf i * (conditionalInput P label i).pmf x) = P.pmf x := by
  classical
  rw [Finset.sum_eq_single (label x)]
  · by_cases hi : 0 < (P.map label).pmf (label x)
    · rw [conditionalInput_eq P label _ hi, ite_eq_left rfl, ← mul_div_assoc, mul_div_cancel_left₀ _ hi.ne']
    · have hz : (P.map label).pmf (label x) = 0 :=
        le_antisymm (le_of_not_gt hi) ((P.map label).nonneg _)
      have hle : P.pmf x ≤ (P.map label).pmf (label x) := by
        change P.pmf x ≤ ∑ a, if label a = label x then P.pmf a else 0
        exact (by simp : P.pmf x = if label x = label x then P.pmf x else 0) ▸
          Finset.single_le_sum (f := fun a => if label a = label x then P.pmf a else 0)
            (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl) (Finset.mem_univ x)
      rw [hz, zero_mul]
      exact (le_antisymm (hz ▸ hle) (P.nonneg x)).symm
  · intro i _ hne
    by_cases hi : 0 < (P.map label).pmf i
    · rw [conditionalInput_eq P label i hi, ite_eq_right (Ne.symm hne), mul_zero]
    · rw [le_antisymm (le_of_not_gt hi) ((P.map label).nonneg _), zero_mul]
  · simp

/-- The entropy plus mean-cell-capacity bound for every input distribution. -/
theorem mutualInfo_partition (W : DMC X Y) (P : ProbDist X) (label : X → I) :
    W.mutualInfo P ≤ shannonEntropy (P.map label) +
      ∑ i, (P.map label).pmf i * cellCapacity W label i := by
  classical
  let w := P.map label
  let R := conditionalInput P label
  let Q (i : I) := (W.joint (R i)).snd
  let Ytag : ProbDist (I × Y) := {
    pmf := fun iy => w.pmf iy.1 * (Q iy.1).pmf iy.2
    nonneg := fun iy => mul_nonneg (w.nonneg iy.1) ((Q iy.1).nonneg iy.2)
    sum_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]
      exact w.sum_one }
  have hY : Ytag.map Prod.snd = (W.joint P).snd := by
    unfold ProbDist.map
    congr 1; funext y
    dsimp [ProbDist.snd, DMC.joint, Ytag, Q]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    erw [input_decomposes P label x]
  have hEntropy : shannonEntropy Ytag = shannonEntropy w +
      ∑ i, w.pmf i * shannonEntropy (Q i) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ y, negPLogP (w.pmf i * (Q i).pmf y)) = _
    simp_rw [negPLogP_mul (w.nonneg i) ((Q i).nonneg _), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, (Q i).sum_one, one_mul]
    ring
  have hCond : (∑ x, P.pmf x * shannonEntropy (dmcRow W x)) =
      ∑ i, w.pmf i * ∑ x, (R i).pmf x * shannonEntropy (dmcRow W x) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul]
    erw [input_decomposes P label x]
  have hExpress (P' : ProbDist X) :
      W.mutualInfo P' = shannonEntropy (W.joint P').snd -
        ∑ x, P'.pmf x * shannonEntropy (dmcRow W x) := by
    unfold DMC.mutualInfo mutualInfo
    rw [dmc_joint_fst, dmc_joint_shannonEntropy]
    ring
  calc
    _ ≤ shannonEntropy w + ∑ i, w.pmf i * W.mutualInfo (R i) := by
      have h := shannonEntropy_map_le Prod.snd Ytag
      rw [hY, hEntropy] at h
      rw [hExpress, hCond]
      simp_rw [hExpress, mul_sub, Finset.sum_sub_distrib]
      change shannonEntropy (W.joint P).snd ≤ shannonEntropy w +
        ∑ i, w.pmf i * shannonEntropy (Q i) at h
      linarith
    _ ≤ _ := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < w.pmf i
      · apply mul_le_mul_of_nonneg_left _ hi.le
        apply le_csSup
        · obtain ⟨b, hb⟩ := dmc_mutualInfo_bddAbove W
          exact ⟨b, fun a ⟨P', _, hP'⟩ => hb ⟨P', hP'⟩⟩
        · refine ⟨R i, ?_, rfl⟩
          intro x hne
          rw [conditionalInput_eq P label i hi, ite_eq_right hne]
      · rw [le_antisymm (le_of_not_gt hi) (w.nonneg _), zero_mul, zero_mul]

/-- The log-sum-exp entropy inequality with natural exponential weights representing
the base-two exponential of each cell capacity. -/
theorem entropy_add_mean_le_logSumExp [Nonempty I] (w : ProbDist I) (a : I → ℝ) :
    shannonEntropy w + ∑ i, w.pmf i * a i ≤ log2 (∑ i, 2 ^ a i) := by
  classical
  let S : ℝ := ∑ i, 2 ^ a i
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (by norm_num) _) Finset.univ_nonempty
  let G : ProbDist I := {
    pmf := fun i => 2 ^ a i / S
    nonneg := fun i => div_nonneg (Real.rpow_nonneg (by norm_num) _) hS.le
    sum_one := by rw [← Finset.sum_div]; exact div_self hS.ne' }
  have hgibbs := klDivergence_nonneg w G (fun i hi => False.elim
    ((div_pos (Real.rpow_pos_of_pos (by norm_num) _) hS).ne' hi))
  have hlog (i : I) : log2 (2 ^ a i) = a i := by
    unfold log2
    rw [Real.log_rpow (by norm_num)]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : 0 < (2 : ℝ)) (by norm_num)]
  have hKL : klDivergence w G =
      log2 S - shannonEntropy w - ∑ i, w.pmf i * a i := by
    unfold klDivergence shannonEntropy
    have ht (i : I) :
        (if w.pmf i ≤ 0 then 0 else w.pmf i * log2 (w.pmf i / G.pmf i))
          = w.pmf i * log2 S - negPLogP (w.pmf i) - w.pmf i * a i := by
      by_cases hi : w.pmf i ≤ 0
      · have hz := le_antisymm hi (w.nonneg i)
        simp [hz, negPLogP]
      · have hp : 0 < w.pmf i := lt_of_not_ge hi
        rw [ite_eq_right hi, negPLogP, ite_eq_right hi, log2_div_pos hp
          (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hS)]
        change w.pmf i * (log2 (w.pmf i) - log2 (2 ^ a i / S)) = _
        rw [log2_div_pos (Real.rpow_pos_of_pos (by norm_num) _) hS, hlog]
        ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_one, one_mul]
  rw [hKL] at hgibbs
  linarith

/-- The partition inequality of Theorem 1(b), for every finite input alphabet and
its finite partition label. -/
theorem capacity_partition [Nonempty X] [Nonempty I] (W : DMC X Y) (label : X → I) :
    W.capacity ≤ log2 (∑ i, 2 ^ cellCapacity W label i) := by
  unfold DMC.capacity
  apply csSup_le
  · exact ⟨_, (ProbDist.uniform : ProbDist X), rfl⟩
  rintro _ ⟨P, rfl⟩
  exact (mutualInfo_partition W P label).trans
    (entropy_add_mean_le_logSumExp (P.map label) (cellCapacity W label))

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit
