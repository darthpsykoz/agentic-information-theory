import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! The discrete convex minorant in the noisy group-testing converse. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The averaged tail of the running-maximum survival probabilities. -/
noncomputable def convexMinorant (D : ℕ) (w : ℕ → ℝ) (u : ℕ) : ℝ :=
  (∑ v ∈ Finset.Icc u D, w v) / ((D : ℝ) + 1)

private theorem convexMinorant_diff (D : ℕ) (w : ℕ → ℝ) {u : ℕ} (hu : u ≤ D) :
    convexMinorant D w (u + 1) - convexMinorant D w u = -w u / ((D : ℝ) + 1) := by
  have hmem : u ∉ Finset.Icc (u + 1) D := by simp
  unfold convexMinorant
  conv_lhs =>
    arg 2
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hu, Finset.sum_insert hmem]
  ring

/-- Lemma 3(1). The average is decreasing and its forward differences
increase. It lies between the survival probability divided by `D+1`
and the survival probability itself. -/
theorem convexMinorant_properties (D : ℕ) (w : ℕ → ℝ)
    (hw₀ : ∀ u ≤ D, 0 ≤ w u) (hw : AntitoneOn w (Set.Iic D)) :
    AntitoneOn (convexMinorant D w) (Set.Iic D) ∧
    MonotoneOn (fun u => convexMinorant D w (u + 1) - convexMinorant D w u) (Set.Iio D) ∧
    ∀ u ≤ D, w u / ((D : ℝ) + 1) ≤ convexMinorant D w u ∧ convexMinorant D w u ≤ w u := by
  have hD : 0 < (D : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    unfold convexMinorant
    apply div_le_div_of_nonneg_right _ hD.le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      exact Finset.mem_Icc.mpr ⟨huv.trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
    · intro z hz _
      exact hw₀ z (Finset.mem_Icc.mp hz).2
  · intro u hu v hv huv
    change convexMinorant D w (u + 1) - convexMinorant D w u ≤
      convexMinorant D w (v + 1) - convexMinorant D w v
    have huD : u ≤ D := (Set.mem_Iio.mp hu).le
    have hvD : v ≤ D := (Set.mem_Iio.mp hv).le
    rw [convexMinorant_diff D w huD, convexMinorant_diff D w hvD]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (hw (Set.mem_Iic.mpr huD) (Set.mem_Iic.mpr hvD) huv)) hD.le
  · intro u hu
    constructor
    · apply div_le_div_of_nonneg_right _ hD.le
      exact Finset.single_le_sum (fun v hv => hw₀ v (Finset.mem_Icc.mp hv).2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hu⟩)
    · apply (div_le_iff₀ hD).mpr
      have hcard : (Finset.Icc u D).card ≤ D + 1 := by
        rw [Nat.card_Icc]
        omega
      calc
        (∑ v ∈ Finset.Icc u D, w v) ≤ ∑ _v ∈ Finset.Icc u D, w u := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨huv, hvD⟩ := Finset.mem_Icc.mp hv
          exact hw hu hvD huv
        _ = ((Finset.Icc u D).card : ℝ) * w u := by simp
        _ ≤ ((D : ℝ) + 1) * w u := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw₀ u hu)
        _ = w u * ((D : ℝ) + 1) := mul_comm _ _

/-- Lemma 3(1) for the running maximum of partial sums, including the
zero-step sum. The argument uses only containment of the events. -/
theorem runningMaximumMinorant_properties {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (increments : ℕ → Ω → ℝ)
    (D : ℕ) (t : ℝ) :
    let w : ℕ → ℝ := fun u => μ.real {ω | ∀ r ≤ u, (∑ j ∈ Finset.range r, increments j ω) ≤ t}
    AntitoneOn (convexMinorant D w) (Set.Iic D) ∧
    MonotoneOn (fun u => convexMinorant D w (u + 1) - convexMinorant D w u) (Set.Iio D) ∧
    ∀ u ≤ D, w u / ((D : ℝ) + 1) ≤ convexMinorant D w u ∧ convexMinorant D w u ≤ w u := by
  dsimp only
  refine convexMinorant_properties D _ (fun _ _ => measureReal_nonneg) ?_
  intro u _ v _ huv
  exact measureReal_mono (fun ω hω r hr => hω r (hr.trans huv)) (measure_ne_top _ _)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
