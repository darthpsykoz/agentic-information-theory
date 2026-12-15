import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityEntropy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring

/-! Counting entropy and density drops to choose the common refinement depth. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem sum_potentialDrops (V : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (V i - V (i+1))) = V 0-V n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

private theorem potentialLargeDrops_card (V : ℕ → ℝ) (n : ℕ) {a K : ℝ} (ha : 0 < a)
    (hmono : ∀ i < n, V (i+1) ≤ V i) (hV : V 0-V n ≤ K) :
    let A := (Finset.range n).filter fun i => a < V i-V (i+1)
    A.card ≤ ⌊K/a⌋₊ := by
  classical
  let A := (Finset.range n).filter fun i => a < V i-V (i+1)
  have hA : (A.card : ℝ)*a ≤ K := calc
    _ = ∑ _ ∈ A, a := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, (V i-V (i+1)) := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range n, (V i-V (i+1)) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ hi _ => sub_nonneg.mpr (hmono _ (Finset.mem_range.mp hi)))
    _ ≤ K := (sum_potentialDrops V n).trans_le hV
  have hKN : 0 ≤ K/a := (div_nonneg (le_trans (by positivity) hA) ha.le)
  exact (Nat.le_floor_iff hKN).mpr ((le_div_iff₀ ha).mpr hA)

/-- At most the sum of the two floored potential budgets can be exceptional.
This is the exact two-potential pigeonhole step used to select a stage depth. -/
theorem exists_depth_of_two_potential_budgets (E D : ℕ → ℝ) {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hE₀ : E 0 ≤ α) (hD₀ : D 0 ≤ β)
    (hE_nonneg : ∀ i, 0 ≤ E i) (hD_nonneg : ∀ i, 0 ≤ D i)
    (hE : Antitone E) (hD : Antitone D) :
    let n := ⌊α/a⌋₊ + ⌊β/b⌋₊ + 1
    ∃ i < n, E i-E (i+1) ≤ a ∧ D i-D (i+1) ≤ b := by
  classical
  let n := ⌊α/a⌋₊ + ⌊β/b⌋₊ + 1
  let A := (Finset.range n).filter fun i => a < E i-E (i+1)
  let B := (Finset.range n).filter fun i => b < D i-D (i+1)
  have hA : A.card ≤ ⌊α/a⌋₊ := potentialLargeDrops_card E n ha
    (fun i _ => hE (Nat.le_succ i)) ((sub_le_self _ (hE_nonneg n)).trans hE₀)
  have hB : B.card ≤ ⌊β/b⌋₊ := potentialLargeDrops_card D n hb
    (fun i _ => hD (Nat.le_succ i)) ((sub_le_self _ (hD_nonneg n)).trans hD₀)
  change ∃ i < n, E i-E (i+1) ≤ a ∧ D i-D (i+1) ≤ b
  by_contra! hh
  have hC : Finset.range n ⊆ A∪B := by
    intro i hi
    rw [Finset.mem_union]
    have hbad := hh i (Finset.mem_range.mp hi)
    by_cases he : a < E i-E (i+1)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,he⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi,hbad (le_of_not_gt he)⟩)
  have hcard := (Finset.card_le_card hC).trans (Finset.card_union_le A B)
  rw [Finset.card_range] at hcard
  dsimp only [n] at hcard
  omega

/-- Explicit round count of Proposition 3. -/
noncomputable def regularityDepthBudget (l P : ℕ) : ℕ :=
  ⌊(2 : ℝ)*(l : ℝ)^5*(2 : ℝ)^l*log2 (2+log2 (P : ℝ))⌋₊ +
    ⌊2*(l : ℝ)/densityLossConstant l⌋₊

/-- With the printed entropy and density budgets, some refinement round has
both potential losses below their exceptional-block tests. -/
theorem exists_pair_regularity_depth {P l : ℕ} (hl : 0 < l) (E D : ℕ → ℝ)
    (hE₀ : E 0 ≤ 2*(l : ℝ)^2*log2 (2+log2 (P : ℝ))) (hD₀ : D 0 ≤ 1)
    (hE_nonneg : ∀ i, 0 ≤ E i) (hD_nonneg : ∀ i, 0 ≤ D i)
    (hE : Antitone E) (hD : Antitone D) :
    ∃ s ∈ Finset.Icc 1 (regularityDepthBudget l P+1),
      E (s-1)-E s ≤ 1/((l : ℝ)^3*(2 : ℝ)^l) ∧
      D (s-1)-D s ≤ densityLossConstant l/(2*(l : ℝ)) := by
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hχ := densityLossConstant_pos hl
  have ha : 0 < (1 : ℝ)/((l : ℝ)^3*(2 : ℝ)^l) := by positivity
  have hb : 0 < densityLossConstant l/(2*(l : ℝ)) := by positivity
  obtain ⟨i,hi,hE',hD'⟩ := exists_depth_of_two_potential_budgets E D ha hb hE₀ hD₀ hE_nonneg hD_nonneg hE hD
  have hA : (2*(l : ℝ)^2*log2 (2+log2 (P : ℝ)))/(1/((l : ℝ)^3*(2 : ℝ)^l)) =
      2*(l : ℝ)^5*(2 : ℝ)^l*log2 (2+log2 (P : ℝ)) := by field_simp <;> ring
  have hB : (1 : ℝ)/(densityLossConstant l/(2*(l : ℝ))) = 2*(l : ℝ)/densityLossConstant l := by field_simp
  rw [hA,hB] at hi
  refine ⟨i+1,Finset.mem_Icc.mpr ⟨by omega,?_⟩,?_,?_⟩
  · unfold regularityDepthBudget
    omega
  · simpa using hE'
  · simpa using hD'

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
