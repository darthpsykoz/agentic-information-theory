import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! Conditional probabilities for the actual independent Poisson piece
and remainder counts in a cell. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

def poissonAtLeastOne (x : ℝ) : ℝ := 1 - exp (-x)

def poissonAtLeastTwo (x : ℝ) : ℝ := 1 - (1 + x) * exp (-x)

theorem poissonAtLeastOne_pos {x : ℝ} (hx : 0 < x) : 0 < poissonAtLeastOne x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))

theorem poissonAtLeastTwo_pos {x : ℝ} (hx : 0 < x) : 0 < poissonAtLeastTwo x := by
  have h := add_one_lt_exp (ne_of_gt hx)
  have hm := mul_lt_mul_of_pos_right h (exp_pos (-x))
  rw [← exp_add, add_neg_cancel, exp_zero] at hm
  exact sub_pos.mpr (by linarith)

theorem poisson_real_Ici_one (x : ℝ≥0) :
    (poissonMeasure x).real (Ici 1) = poissonAtLeastOne x := by
  rw [show Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext n; simp; omega,
    probReal_compl_eq_one_sub (measurableSet_singleton _), poissonMeasure_real_singleton]
  simp [poissonAtLeastOne]

theorem poisson_real_Ici_two (x : ℝ≥0) :
    (poissonMeasure x).real (Ici 2) = poissonAtLeastTwo x := by
  rw [show Ici (2 : ℕ) = ({0} ∪ {1} : Set ℕ)ᶜ by ext n; simp; omega,
    probReal_compl_eq_one_sub ((measurableSet_singleton _).union (measurableSet_singleton _)),
    measureReal_union (by simp) (measurableSet_singleton _),
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp [poissonAtLeastTwo]
  ring

/-- The independent laws of the transmitted piece and its remainder. -/
def poissonCellLaw (a b : ℝ≥0) : Measure (ℕ × ℕ) :=
  (poissonMeasure a).prod (poissonMeasure b)

private theorem poissonCellLaw_sum (a b : ℝ≥0) :
    (poissonCellLaw a b).map (fun z => z.1 + z.2) = poissonMeasure (a+b) :=
  poissonMeasure_conv_poissonMeasure a b

private theorem poissonCellLaw_condition_denominator (a b : ℝ≥0) (E : Set ℕ) :
    (poissonCellLaw a b).real ((fun z => z.1 + z.2) ⁻¹' E) = (poissonMeasure (a+b)).real E := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (by fun_prop) (show MeasurableSet E from .of_discrete),
    poissonCellLaw_sum]

private theorem poissonCellLaw_rectangle (a b : ℝ≥0) (E F : Set ℕ) :
    (poissonCellLaw a b).real (E ×ˢ F) = (poissonMeasure a).real E * (poissonMeasure b).real F := by
  rw [poissonCellLaw, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

/-- The conditional probability of a split-count event under a specified
event on the total number of packets in its cell. -/
def poissonCellConditioned (a b : ℝ≥0) (total : Set ℕ) (event : Set (ℕ × ℕ)) : ℝ :=
  (poissonCellLaw a b).real (event ∩ ((fun z => z.1 + z.2) ⁻¹' total)) /
    (poissonCellLaw a b).real ((fun z => z.1 + z.2) ⁻¹' total)

/-- Conditioning a product law on one event in each coordinate
preserves its product form. -/
theorem conditional_product_rectangle {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure δ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set α) (F : Set δ) :
    ProbabilityTheory.cond (μ.prod ν) (E ×ˢ F) =
      (ProbabilityTheory.cond μ E).prod (ProbabilityTheory.cond ν F) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
    Measure.prod_prod, ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _))]

/-- The probabilities below are evaluations of the conditional
probability measure on the total-count event. -/
theorem poissonCellConditioned_eq_cond (a b : ℝ≥0) (total : Set ℕ) (event : Set (ℕ × ℕ)) :
    poissonCellConditioned a b total event =
      (ProbabilityTheory.cond (poissonCellLaw a b) ((fun z => z.1 + z.2) ⁻¹' total)).real event := by
  unfold poissonCellConditioned ProbabilityTheory.cond
  simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [Measure.restrict_apply (show MeasurableSet event from .of_discrete), div_eq_inv_mul]

/-- All eight split-count identities in Lemma 3. The laws underneath
these equalities may be arbitrary. -/
theorem count_event_rectangles (m n : ℕ) :
    ((m = 0 ∧ 1 ≤ m+n) ↔ (m = 0 ∧ 1 ≤ n)) ∧
    ((m = 1 ∧ 1 ≤ m+n) ↔ m = 1) ∧
    (∀ j, 1 ≤ j → ((j ≤ m ∧ 1 ≤ m+n) ↔ j ≤ m)) ∧
    ((m = 0 ∧ 2 ≤ m+n) ↔ (m = 0 ∧ 2 ≤ n)) ∧
    ((m = 1 ∧ 2 ≤ m+n) ↔ (m = 1 ∧ 1 ≤ n)) ∧
    ((2 ≤ m ∧ 2 ≤ m+n) ↔ 2 ≤ m) ∧
    ((m = 0 ∧ m+n = 1) ↔ (m = 0 ∧ n = 1)) ∧
    ((m = 1 ∧ m+n = 1) ↔ (m = 1 ∧ n = 0)) := by
  refine ⟨by omega, by omega, fun j hj => by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Actual probabilities of 0, 1, and at least 2 for a G1 piece.
The numerator law is the product of two Poisson counts before
conditioning their sum to be positive. -/
theorem poissonCell_G1_probabilities (a b : ℝ≥0) :
    poissonCellConditioned a b (Ici 1) ({0} ×ˢ univ) =
      exp (-a) * poissonAtLeastOne b / poissonAtLeastOne ((a : ℝ)+b) ∧
    poissonCellConditioned a b (Ici 1) ({1} ×ˢ univ) =
      (a : ℝ) * exp (-a) / poissonAtLeastOne ((a : ℝ)+b) ∧
    poissonCellConditioned a b (Ici 1) (Ici 2 ×ˢ univ) =
      poissonAtLeastTwo a / poissonAtLeastOne ((a : ℝ)+b) := by
  have he₀ : ({0} ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 1) = {0} ×ˢ Ici 1 := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  have he₁ : ({1} ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 1) =
      ({1} ×ˢ univ) := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  have he₂ : (Ici 2 ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 1) =
      (Ici 2 ×ˢ univ) := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  simp only [poissonCellConditioned, he₀, he₁, he₂, poissonCellLaw_condition_denominator,
    poissonCellLaw_rectangle, poisson_real_Ici_one, poisson_real_Ici_two, poissonMeasure_real_singleton,
    probReal_univ, NNReal.coe_add]
  norm_num
  ring

/-- Actual probabilities of 0, 1, and at least 2 for a G2 piece,
conditioned on at least two packets in the full cell. -/
theorem poissonCell_G2_probabilities (d r : ℝ≥0) :
    poissonCellConditioned d r (Ici 2) ({0} ×ˢ univ) =
      exp (-d) * poissonAtLeastTwo r / poissonAtLeastTwo ((d : ℝ)+r) ∧
    poissonCellConditioned d r (Ici 2) ({1} ×ˢ univ) =
      (d : ℝ) * exp (-d) * poissonAtLeastOne r / poissonAtLeastTwo ((d : ℝ)+r) ∧
    poissonCellConditioned d r (Ici 2) (Ici 2 ×ˢ univ) =
      poissonAtLeastTwo d / poissonAtLeastTwo ((d : ℝ)+r) := by
  have he₀ : ({0} ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 2) = {0} ×ˢ Ici 2 := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  have he₁ : ({1} ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 2) =
      ({1} ×ˢ Ici 1) := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  have he₂ : (Ici 2 ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' Ici 2) =
      (Ici 2 ×ˢ univ) := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ici]
    omega
  simp only [poissonCellConditioned, he₀, he₁, he₂, poissonCellLaw_condition_denominator,
    poissonCellLaw_rectangle, poisson_real_Ici_one, poisson_real_Ici_two, poissonMeasure_real_singleton,
    probReal_univ, NNReal.coe_add]
  norm_num
  ring

/-- The piece of a known-singleton cell contains its packet with
probability equal to its fraction of the original measure. -/
theorem poissonCell_singleton_probability (a b : ℝ≥0) (ht : 0 < a+b) :
    poissonCellConditioned a b {1} ({1} ×ˢ univ) = (a : ℝ) / ((a : ℝ)+b) := by
  have he : ({1} ×ˢ univ) ∩ ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {1}) = {1} ×ˢ {0} := by
    ext ⟨m,n⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage]
    omega
  rw [poissonCellConditioned, he, poissonCellLaw_condition_denominator, poissonCellLaw_rectangle]
  simp only [poissonMeasure_real_singleton, pow_one, pow_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, mul_one, NNReal.coe_add, neg_add, exp_add]
  have hsum : 0 < (a : ℝ) + (b : ℝ) := by exact_mod_cast ht
  field_simp [hsum.ne', exp_ne_zero]

/-- Proposition 1. A rectangle contained in the collision event must
certify two points on one side or one point on each side. -/
theorem product_cell_trichotomy (A₁ A₂ : Set ℕ)
    (h : A₁ ×ˢ A₂ ⊆ {x | 2 ≤ x.1 + x.2}) :
    A₁ ⊆ Ici 2 ∨ A₂ ⊆ Ici 2 ∨ (A₁ ⊆ Ici 1 ∧ A₂ ⊆ Ici 1) := by
  by_cases h₀ : 0 ∈ A₁
  · right
    left
    intro n hn
    simpa using h (show (0,n) ∈ A₁ ×ˢ A₂ from ⟨h₀, hn⟩)
  have h₁ : A₁ ⊆ Ici 1 := by
    intro n hn
    change 1 ≤ n
    by_contra! hh
    have he : n = 0 := by omega
    exact h₀ (he ▸ hn)
  by_cases ho : 1 ∈ A₁
  · right
    right
    refine ⟨h₁, fun n hn => ?_⟩
    have hh := h (show (1,n) ∈ A₁ ×ˢ A₂ from ⟨ho, hn⟩)
    change 2 ≤ 1+n at hh
    change 1 ≤ n
    omega
  · left
    intro n hn
    have hl := h₁ hn
    change 1 ≤ n at hl
    change 2 ≤ n
    by_contra! hh
    have he : n = 1 := by omega
    exact ho (he ▸ hn)

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
