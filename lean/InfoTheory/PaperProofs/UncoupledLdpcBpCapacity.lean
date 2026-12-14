import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Scalar steps in the uncoupled LDPC density-evolution argument. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The scalar convergence implication in the proof of Theorem 1(1), given
the one-step entropy descent and the entropy bound by the first moment. -/
theorem entropyConvergesOfDescent (H r : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) (hr : ∀ n, r n ∈ Set.Icc 0 1)
    (hH : ∀ n, 0 ≤ H n ∧ H n ≤ Real.sqrt (1 - r n))
    (hstep : ∀ n, δ * (1 - r n ^ m) ≤ H n - H (n + 1)) :
    Tendsto r atTop (𝓝 1) ∧ Tendsto H atTop (𝓝 0) := by
  have hp (n : ℕ) : r n ^ m ≤ r n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_right (hr n).1 (pow_le_one₀ (hr n).1 (hr n).2)
  have hbound (n : ℕ) : δ * (1 - r n) ≤ H n - H (n + 1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hp n) 1) hδ.le).trans (hstep n)
  have hanti : Antitone H := antitone_nat_of_succ_le fun n => by
    have hnonneg := mul_nonneg hδ.le (sub_nonneg.mpr (hr n).2)
    linarith [hbound n]
  have hlim : Tendsto H atTop (𝓝 (⨅ n, H n)) :=
    tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr fun n => (hH n).1⟩
  have hdiff : Tendsto (fun n => H n - H (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hupper : Tendsto (fun n => (H n - H (n + 1)) / δ) atTop (𝓝 0) := by
    simpa using hdiff.div_const δ
  have hgap : Tendsto (fun n => 1 - r n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => sub_nonneg.mpr (hr n).2)
      (fun n => (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hbound n))
  constructor
  · simpa using hgap.const_sub 1
  · have hsqrt : Tendsto (fun n => Real.sqrt (1 - r n)) atTop (𝓝 0) := by
      have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      rw [Real.sqrt_zero] at hcont
      exact hcont.comp hgap
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun n => (hH n).1) (fun n => (hH n).2)

/-- The geometric truncation inequality of Lemma 4, indexed from zero. -/
theorem harmonicGeometricTruncation {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (M : ℕ) :
    (1 - r ^ M) * (∑' n : ℕ, r ^ n / (n + 1)) ≤
      ∑ n ∈ Finset.range M, r ^ n / (n + 1) := by
  let a (n : ℕ) : ℝ := r ^ n / (n + 1)
  change (1 - r ^ M) * (∑' n, a n) ≤ ∑ n ∈ Finset.range M, a n
  have hsum : Summable a := (summable_geometric_of_lt_one hr.le hr1).of_nonneg_of_le
    (fun n => by dsimp [a]; positivity)
    (fun n => by
      dsimp [a]
      apply div_le_self (pow_nonneg hr.le _)
      exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have htail : (∑' n, a (n + M)) ≤ r ^ M * (∑' n, a n) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff M).2 hsum)
      (hsum.mul_left _)
    dsimp [a]
    rw [pow_add, mul_comm (r ^ n), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    apply div_le_div_of_nonneg_left (pow_nonneg hr.le _) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hsplit := hsum.sum_add_tsum_nat_add M
  rw [sub_mul, sub_le_iff_le_add]
  linarith

run_cmd do
  for result in #[``entropyConvergesOfDescent, ``harmonicGeometricTruncation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
