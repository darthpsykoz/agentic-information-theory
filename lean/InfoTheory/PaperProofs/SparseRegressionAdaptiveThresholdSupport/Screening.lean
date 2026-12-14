import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The deterministic leave-one-column-out coupling for the actual residual screen. -/

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open Finset Matrix

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def regressionIndicator {p : ℕ} (A : Finset (Fin p)) : Fin p → ℝ :=
  fun j => if j ∈ A then 1 else 0

/-- The actual residual (y-X\mathbf 1_A) with its Euclidean norm. -/
noncomputable def screeningResidual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (A : Finset (Fin p)) : Block n :=
  y - WithLp.toLp 2 (X *ᵥ regressionIndicator A)

noncomputable def columnScore {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (r : Block n) (j : Fin p) : ℝ :=
  ∑ i, X i j * r i

/-- Perform one round, with a specified set of eligible columns. Empty or zero
residual rounds preserve the active set. -/
noncomputable def screeningStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (allowed A : Finset (Fin p)) : Finset (Fin p) := by
  classical
  let r := screeningResidual X y A
  exact if r = 0 then A else A ∪ (allowed \ A).filter (fun j => t * ‖r‖ ≤ columnScore X r j)

/-- The finite active-set trajectory. Once the paper's algorithm halts,
repeating the step keeps the active set constant. -/
noncomputable def screeningActive {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (allowed : Finset (Fin p)) : ℕ → Finset (Fin p)
  | 0 => ∅
  | s+1 => screeningStep X y t allowed (screeningActive X y t allowed s)

private theorem subset_screeningStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (allowed A : Finset (Fin p)) :
    A ⊆ screeningStep X y t allowed A := by
  unfold screeningStep
  dsimp only
  split <;> simp [subset_union_left]

private theorem screeningStep_eq_of_erase_notMem {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (j : Fin p) (A : Finset (Fin p))
    (h : j ∉ screeningStep X y t univ A) :
    screeningStep X y t (univ.erase j) A = screeningStep X y t univ A := by
  classical
  unfold screeningStep at h ⊢
  dsimp only at h ⊢
  split_ifs with hr
  · rfl
  · rw [if_neg hr] at h
    ext i
    by_cases hi : i = j
    · subst i
      have ha : j ∉ A := fun hj => h (mem_union_left _ hj)
      rw [iff_false_intro h]
      simp [ha]
    · simp [hi]

/-- The original and the leave-one-out active sets coincide up to the first
round that adds the excluded column. Their residual vectors then coincide too. -/
theorem screeningActive_leave_one_out {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (j : Fin p) (r : ℕ)
    (h : j ∉ screeningActive X y t univ r) :
    screeningActive X y t (univ.erase j) r = screeningActive X y t univ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hprev : j ∉ screeningActive X y t univ r :=
      fun hj => h (subset_screeningStep X y t univ _ hj)
    simp only [screeningActive] at h ⊢
    rw [ih hprev, screeningStep_eq_of_erase_notMem X y t j _ h]

/-- Pathwise event containment used by the false-selection budget. A column
selected in the original run passes a nonzero leave-one-out residual test. -/
theorem screening_firstHit_leave_one_out {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Block n) (t : ℝ) (j : Fin p) (R : ℕ) (h : j ∈ screeningActive X y t univ R) :
    ∃ r < R,
      let res := screeningResidual X y (screeningActive X y t (univ.erase j) r)
      res ≠ 0 ∧ t * ‖res‖ ≤ columnScore X res j := by
  classical
  induction R with
  | zero => simp [screeningActive] at h
  | succ R ih =>
    by_cases hp : j ∈ screeningActive X y t univ R
    · obtain ⟨r,hr,ht⟩ := ih hp
      exact ⟨r, hr.trans_le (Nat.le_succ R), ht⟩
    · refine ⟨R, Nat.lt_succ_self R, ?_⟩
      rw [screeningActive_leave_one_out X y t j R hp]
      have hm : j ∈ screeningStep X y t univ (screeningActive X y t univ R) := h
      unfold screeningStep at hm
      dsimp only at hm
      split_ifs at hm with hz
      · exact (hp hm).elim
      · exact ⟨hz, (mem_filter.mp ((mem_union.mp hm).resolve_left hp)).2⟩

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
