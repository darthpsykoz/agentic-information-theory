import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.RowLaws
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.FiniteImprovement
import Mathlib.Analysis.Convex.StdSimplex

/-! The strict improvement step for the actual finite run-length channel. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open Set MeasureTheory

noncomputable section

/-- The complete output alphabet for inputs up to length `N+1`. The zero
coordinate is allowed and has zero probability. -/
abbrev Output (N : ℕ) := Fin (2*N+3)

/-- The actual row probabilities restricted to a finite output alphabet. -/
def finiteRow (N : ℕ) (p : Icc (0 : ℝ) 1) (n : ℕ) (y : Output N) : ℝ :=
  (duplicationRow p n).real {(y : ℕ)}

def truncatedOutputLaw (N : ℕ) (p : Icc (0 : ℝ) 1) (P : Fin N → ℝ) (y : Output N) : ℝ :=
  ∑ i, P i * finiteRow N p (i.val+1) y

def truncatedConditionalEntropy (N : ℕ) (p : Icc (0 : ℝ) 1) (P : Fin N → ℝ) : ℝ :=
  ∑ i, P i * finiteEntropy (finiteRow N p (i.val+1))

def truncatedMean (N : ℕ) (P : Fin N → ℝ) : ℝ :=
  ∑ i, P i * ((i.val : ℝ)+1)

private theorem truncatedMean_ge_one (N : ℕ) (P : Fin N → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hPs : ∑ i, P i = 1) : 1 ≤ truncatedMean N P := by
  calc
    _ = ∑ i, P i := hPs.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_nonneg (hP i) (show (0 : ℝ) ≤ i.val by positivity)]

/-- Theorem 1's strict finite-support improvement for every distribution
on runs of lengths 1 through N, using the actual binomial channel. -/
theorem duplication_strict_truncation_step (N : ℕ) (p : Icc (0 : ℝ) 1)
    (hp : 0 < (p : ℝ)) (P : Fin N → ℝ) (hP : ∀ i, 0 ≤ P i) (hPs : ∑ i, P i = 1) :
    let Q := truncatedOutputLaw N p P
    let W := finiteRow N p (N+1)
    let h := truncatedConditionalEntropy N p P
    let m := truncatedMean N P
    ∃ u ∈ Ioo (0 : ℝ) 1,
      (finiteEntropy (fun y => (1-u)*Q y + u*W y) - ((1-u)*h + u*finiteEntropy W)) /
          ((1-u)*m + u*((N : ℝ)+1)) > (finiteEntropy Q-h)/m := by
  dsimp only
  let y₀ : Output N := ⟨2*(N+1), by omega⟩
  have hQ0 : truncatedOutputLaw N p P y₀ = 0 := by
    unfold truncatedOutputLaw finiteRow
    apply Finset.sum_eq_zero
    intro i _
    rw [duplicationRow_atom, ite_eq_right (fun h => by
      have hi := i.isLt
      have ha : (y₀ : ℕ) ≤ 2*(i.val+1) := h.2
      dsimp [y₀] at ha
      omega), mul_zero]
  have hW0 : 0 < finiteRow N p (N+1) y₀ := by
    change 0 < (duplicationRow p (N+1)).real {2*(N+1)}
    rw [duplicationRow_top_atom]
    positivity
  have hmean : 0 < truncatedMean N P := zero_lt_one.trans_le (truncatedMean_ge_one N P hP hPs)
  refine strict_rate_of_exclusive_atom _ _ ?_ ?_ y₀ hQ0 hW0 _ _ _ hmean (by positivity)
  · intro y
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (by unfold finiteRow; positivity)
  · intro y
    unfold finiteRow
    positivity

/-- The truncated information per average input bit. -/
def truncatedRate (N : ℕ) (p : Icc (0 : ℝ) 1) (P : Fin N → ℝ) : ℝ :=
  (finiteEntropy (truncatedOutputLaw N p P) - truncatedConditionalEntropy N p P) / truncatedMean N P

/-- The finite truncated capacity, using the entropy in nats of the actual run channel. -/
def truncatedCapacity (N : ℕ) (p : Icc (0 : ℝ) 1) : ℝ :=
  sSup (truncatedRate N p '' stdSimplex ℝ (Fin N))

/-- The first claim in Theorem 1(1): the truncated capacity is attained. -/
theorem truncatedCapacity_attained (N : ℕ) (hN : 0 < N) (p : Icc (0 : ℝ) 1) :
    ∃ P ∈ stdSimplex ℝ (Fin N), truncatedRate N p P = truncatedCapacity N p ∧
      IsMaxOn (truncatedRate N p) (stdSimplex ℝ (Fin N)) P := by
  have hQ (y : Output N) : Continuous (fun P => truncatedOutputLaw N p P y) := by
    unfold truncatedOutputLaw
    fun_prop
  have hH : Continuous (fun P => finiteEntropy (truncatedOutputLaw N p P)) := by
    unfold finiteEntropy
    exact continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp (hQ y)
  have hc : Continuous (truncatedConditionalEntropy N p) := by
    unfold truncatedConditionalEntropy
    fun_prop
  have hm : Continuous (truncatedMean N) := by
    unfold truncatedMean
    fun_prop
  have hrate : ContinuousOn (truncatedRate N p) (stdSimplex ℝ (Fin N)) := by
    unfold truncatedRate
    exact (hH.sub hc).continuousOn.div hm.continuousOn fun P hP =>
      (zero_lt_one.trans_le (truncatedMean_ge_one N P hP.1 hP.2)).ne'
  have hne : (stdSimplex ℝ (Fin N)).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (⟨0, hN⟩ : Fin N)⟩
  obtain ⟨P, hP, hmax⟩ := (isCompact_stdSimplex ℝ (Fin N)).exists_isMaxOn hne hrate
  have hbdd : BddAbove (truncatedRate N p '' stdSimplex ℝ (Fin N)) :=
    ⟨truncatedRate N p P, fun _ ⟨Q, hQ, hEq⟩ => hEq ▸ hmax hQ⟩
  refine ⟨P, hP, le_antisymm (le_csSup hbdd ⟨P, hP, rfl⟩) (csSup_le (hne.image _) ?_), hmax⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact hmax hQ

private theorem finiteEntropy_output_extend (N : ℕ) (Q : ℕ → ℝ)
    (hQ : ∀ s ≥ 2*N+3, Q s = 0) :
    finiteEntropy (fun y : Output (N+1) => Q y.val) =
      finiteEntropy (fun y : Output N => Q y.val) := by
  unfold finiteEntropy
  change (∑ y : Fin ((2*N+3)+1+1), Real.negMulLog (Q y.val)) = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [hQ (2*N+3) (by omega), hQ (2*N+3+1) (by omega), Real.negMulLog_zero, add_zero, add_zero]

private theorem finiteRow_output_zero (p : Icc (0 : ℝ) 1) (n s : ℕ) (hs : 2*n < s) :
    (duplicationRow p n).real {s} = 0 := by
  rw [duplicationRow_atom, ite_eq_right (fun h => (not_le_of_gt hs) h.2)]

private theorem finiteRow_entropy_extend (N : ℕ) (p : Icc (0 : ℝ) 1) (n : ℕ) (hn : n ≤ N+1) :
    finiteEntropy (finiteRow (N+1) p n) = finiteEntropy (finiteRow N p n) :=
  finiteEntropy_output_extend N (fun s => (duplicationRow p n).real {s})
    (fun s hs => finiteRow_output_zero p n s (by omega))

private theorem truncatedRate_snoc (N : ℕ) (p : Icc (0 : ℝ) 1) (P : Fin N → ℝ) (u : ℝ) :
    truncatedRate (N+1) p (Fin.snoc (fun i => (1-u)*P i) u) =
      (finiteEntropy (fun y => (1-u)*truncatedOutputLaw N p P y + u*finiteRow N p (N+1) y) -
        ((1-u)*truncatedConditionalEntropy N p P + u*finiteEntropy (finiteRow N p (N+1)))) /
        ((1-u)*truncatedMean N P + u*((N : ℝ)+1)) := by
  unfold truncatedRate
  have hmean : truncatedMean (N+1) (Fin.snoc (fun i => (1-u)*P i) u) =
      (1-u)*truncatedMean N P + u*((N : ℝ)+1) := by
    simp only [truncatedMean, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
      Fin.snoc_last, Fin.val_last, Finset.mul_sum, mul_assoc]
  have hcond : truncatedConditionalEntropy (N+1) p (Fin.snoc (fun i => (1-u)*P i) u) =
      (1-u)*truncatedConditionalEntropy N p P + u*finiteEntropy (finiteRow N p (N+1)) := by
    have he (i : Fin N) := finiteRow_entropy_extend N p (i.val+1) (by omega)
    simp only [truncatedConditionalEntropy, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
      Fin.snoc_last, Fin.val_last, Finset.mul_sum, mul_assoc, he,
      finiteRow_entropy_extend N p (N+1) le_rfl]
  let F : ℕ → ℝ := fun s =>
    (1-u)*(∑ i : Fin N, P i * (duplicationRow p (i.val+1)).real {s}) +
      u*(duplicationRow p (N+1)).real {s}
  have hOut : truncatedOutputLaw (N+1) p (Fin.snoc (fun i => (1-u)*P i) u) =
      fun y => F y.val := by
    funext y
    simp only [F, truncatedOutputLaw, finiteRow, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.val_castSucc, Fin.snoc_last, Fin.val_last, Finset.mul_sum, mul_assoc]
  have hzero (s : ℕ) (hs : 2*N+3 ≤ s) : F s = 0 := by
    have hrow (i : Fin N) := finiteRow_output_zero p (i.val+1) s (by omega)
    simp [F, hrow, finiteRow_output_zero p (N+1) s (by omega)]
  rw [hmean, hcond, hOut, finiteEntropy_output_extend N F hzero]
  rfl

/-- The actual finite truncated capacities strictly increase at every cut. -/
theorem truncatedCapacity_strict_succ (N : ℕ) (hN : 0 < N)
    (p : Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ)) :
    truncatedCapacity N p < truncatedCapacity (N+1) p := by
  obtain ⟨P, hP, hrate, _⟩ := truncatedCapacity_attained N hN p
  obtain ⟨u, hu, hgain⟩ := duplication_strict_truncation_step N p hp P hP.1 hP.2
  let P' : Fin (N+1) → ℝ := Fin.snoc (fun i => (1-u)*P i) u
  have hP' : P' ∈ stdSimplex ℝ (Fin (N+1)) := by
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [P', Fin.snoc_last] using hu.1.le
      · simpa only [P', Fin.snoc_castSucc] using mul_nonneg (sub_nonneg.mpr hu.2.le) (hP.1 i)
    · simp only [P', Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, ← Finset.mul_sum,
        hP.2, mul_one, sub_add_cancel]
  obtain ⟨Q, _, hnext, hmax⟩ := truncatedCapacity_attained (N+1) (by omega) p
  rw [← hrate, ← hnext]
  refine lt_of_lt_of_le ?_ (hmax hP')
  rw [show P' = Fin.snoc (fun i => (1-u)*P i) u from rfl, truncatedRate_snoc]
  exact hgain

theorem truncatedCapacity_one (p : Icc (0 : ℝ) 1) : truncatedCapacity 1 p = 0 := by
  obtain ⟨P, hP, hrate, _⟩ := truncatedCapacity_attained 1 (by omega) p
  have h₀ : P 0 = 1 := by simpa only [Fin.sum_univ_one] using hP.2
  have hout : truncatedOutputLaw 1 p P = finiteRow 1 p 1 := by
    funext y
    unfold truncatedOutputLaw
    rw [Fin.sum_univ_one, h₀, one_mul] <;> rfl
  rw [← hrate]
  simp [truncatedRate, hout, truncatedConditionalEntropy,
    truncatedMean, Fin.sum_univ_one, h₀]

end

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
