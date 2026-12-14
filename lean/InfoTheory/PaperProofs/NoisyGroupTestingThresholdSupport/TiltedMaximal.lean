import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! The finite maximal-deviation inequality used by the deletion tilt. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- A partial sum up to the first `r` coordinates of a finite array. -/
def walkPrefix {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (r : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), X i ω

/-- Kolmogorov's maximal inequality for the finite experiments in the
manuscript, proved by partitioning by the first crossing. -/
theorem finiteWalk_maximal_bound {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (X : Fin d → Ω → ℝ) (hInd : iIndepFun X μ)
    (hzero : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : 0 < b) :
    1 - (∫ ω, (∑ i, X i ω)^2 ∂μ)/b^2 ≤
      μ.real {ω | ∀ r ≤ d, |walkPrefix X r ω| ≤ b} := by
  classical
  let S := walkPrefix X
  let W (ω : Ω) := ∑ i, X i ω
  let A (r : Fin (d+1)) : Set Ω :=
    {ω | b < |S r.val ω| ∧ ∀ j < r.val, |S j ω| ≤ b}
  let B : Set Ω := {ω | ∃ r ≤ d, b < |S r ω|}
  have hA (r : Fin (d+1)) : MeasurableSet (A r) := (A r).to_countable.measurableSet
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hdisj : Pairwise (fun r k => Disjoint (A r) (A k)) := by
    intro r k hne
    rw [Set.disjoint_left]
    intro ω hr hk
    rcases lt_or_gt_of_ne (show r.val ≠ k.val from fun h => hne (Fin.ext h)) with h | h
    · exact (not_lt_of_ge (hk.2 r.val h)) hr.1
    · exact (not_lt_of_ge (hr.2 k.val h)) hk.1
  have hu : (⋃ r, A r) = B := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r.val, Nat.le_of_lt_succ r.isLt, hr.1⟩
    · intro h
      have h' : ∃ r, r ≤ d ∧ b < |S r ω| := h
      obtain ⟨hnd, hcross⟩ := Nat.find_spec h'
      refine ⟨⟨Nat.find h', Nat.lt_succ_of_le hnd⟩, hcross, ?_⟩
      intro j hj
      by_contra! hbad
      exact Nat.find_min h' hj ⟨(Nat.le_of_lt hj).trans hnd, hbad⟩
  have hr (r : Fin (d+1)) : b^2 * μ.real (A r) ≤ ∫ ω in A r, (W ω)^2 ∂μ := by
    let P := Finset.univ.filter fun i : Fin d => i.val < r.val
    let Q := Finset.univ.filter fun i : Fin d => ¬i.val < r.val
    let Z (ω : Ω) := ∑ i ∈ Q, X i ω
    let past (ω : Ω) (i : P) := X i.val ω
    let future (ω : Ω) (i : Q) := X i.val ω
    let pre (j : ℕ) (w : P → ℝ) :=
      ∑ i : P, if i.val.val < j then w i else 0
    have hP (j : ℕ) (hj : j ≤ r.val) (ω : Ω) : S j ω = pre j (past ω) := by
      change S j ω = ∑ i : P, if i.val.val < j then X i.val ω else 0
      rw [Finset.sum_coe_sort P (fun i : Fin d => if i.val < j then X i ω else 0), ← Finset.sum_filter]
      have heq : Finset.univ.filter (fun i : Fin d => i.val < j) =
          P.filter (fun i : Fin d => i.val < j) := by
        ext i
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.trans_le hj, h⟩, And.right⟩
      dsimp only [S, walkPrefix]
      rw [heq]
    have hZ (ω : Ω) : Z ω = ∑ i : Q, future ω i := by
      change Z ω = ∑ i : Q, X i.val ω
      rw [Finset.sum_coe_sort Q (fun i => X i ω)]
    have hW (ω : Ω) : W ω = S r.val ω + Z ω := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < r.val)
        (fun i => X i ω)).symm
    have hZ0 : ∫ ω, Z ω ∂μ = 0 := by
      simp [Z, integral_finsetSum, Integrable.of_finite, hzero]
    let a : Set (P → ℝ) := {w | b < |pre r.val w| ∧ ∀ j < r.val, |pre j w| ≤ b}
    have hmeaspre (j : ℕ) : Measurable (pre j) := by
      exact Finset.measurable_sum _ fun i _ => by
        by_cases hi : i.val.val < j
        · simpa [hi] using (measurable_pi_apply i : Measurable fun w : P → ℝ => w i)
        · simp [hi]
    have hmeasa : MeasurableSet a := by
      have heq : a =
          {w | b < |pre r.val w|} ∩ ⋂ j : ℕ, {w | j < r.val → |pre j w| ≤ b} := by
        ext w
        simp [a]
      rw [heq]
      apply (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeaspre _))).inter
      refine MeasurableSet.iInter fun j => ?_
      by_cases hj : j < r.val
      · simpa [hj] using measurableSet_le (continuous_abs.measurable.comp (hmeaspre j)) measurable_const
      · simp [hj]
    have hPA : A r = past ⁻¹' a := by
      ext ω
      change (b < |S r.val ω| ∧ ∀ j < r.val, |S j ω| ≤ b) ↔
        (b < |pre r.val (past ω)| ∧ ∀ j < r.val, |pre j (past ω)| ≤ b)
      rw [hP _ le_rfl]
      exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [hP j hj.le]
    have hdisjPQ : Disjoint P Q := by
      simp [P, Q, Finset.disjoint_filter]
    have hsep : IndepFun past future μ :=
      iIndepFun.indepFun_finset P Q hdisjPQ hInd (fun _ => measurable_of_countable _)
    let U := (A r).indicator (S r.val)
    have hU : U = fun ω => (a.indicator (pre r.val)) (past ω) := by
      funext ω
      rw [show U ω = (A r).indicator (S r.val) ω from rfl, hPA]
      by_cases h : past ω ∈ a
      · rw [indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h), hP _ le_rfl]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (mem_preimage.mp h'))]
    have hI : IndepFun U Z μ := by
      rw [hU, show Z = fun ω => ∑ i : Q, future ω i from funext hZ]
      exact hsep.comp ((hmeaspre _).indicator hmeasa)
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    have hcross : ∫ ω in A r, S r.val ω * Z ω ∂μ = 0 := by
      rw [← integral_indicator (hA r)]
      have heq : (A r).indicator (fun ω => S r.val ω * Z ω) = U * Z := by
        funext ω
        by_cases h : ω ∈ A r <;> simp [U, h]
      rw [heq, hI.integral_mul_eq_mul_integral
        (measurable_of_countable U).aestronglyMeasurable (measurable_of_countable Z).aestronglyMeasurable,
        hZ0, mul_zero]
    have hsq : (∫ ω in A r, (W ω)^2 ∂μ) =
        (∫ ω in A r, (S r.val ω)^2 ∂μ) + ∫ ω in A r, (Z ω)^2 ∂μ := by
      simp_rw [hW]
      calc
        _ = ∫ ω in A r, ((S r.val ω)^2 + 2*(S r.val ω * Z ω)) + (Z ω)^2 ∂μ := by
          congr 1
          funext ω
          ring
        _ = ((∫ ω in A r, (S r.val ω)^2 ∂μ) +
            2*(∫ ω in A r, S r.val ω * Z ω ∂μ)) + ∫ ω in A r, (Z ω)^2 ∂μ := by
          simp [integral_add, Integrable.of_finite, integral_const_mul]
        _ = _ := by rw [hcross]; ring
    rw [hsq]
    have hconst : b^2 * μ.real (A r) = ∫ _ in A r, b^2 ∂μ := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    apply (le_add_of_nonneg_right (integral_nonneg (fun ω => sq_nonneg (Z ω)))).trans'
    rw [hconst]
    refine setIntegral_mono_on Integrable.of_finite Integrable.of_finite (hA r) fun ω hω => ?_
    have hn := (hω : ω ∈ A r).1
    rw [← sq_abs (S r.val ω)]
    exact pow_le_pow_left₀ hb.le hn.le _
  have hsum : b^2 * μ.real B ≤ ∫ ω, (W ω)^2 ∂μ := by
    calc
      _ = ∑ r : Fin (d+1), b^2 * μ.real (A r) := by
        rw [← hu, measureReal_iUnion_fintype hdisj hA, Finset.mul_sum]
      _ ≤ ∑ r : Fin (d+1), ∫ ω in A r, (W ω)^2 ∂μ := Finset.sum_le_sum fun r _ => hr r
      _ = ∫ ω in B, (W ω)^2 ∂μ := by
        rw [← hu, integral_iUnion_fintype hA hdisj (fun _ => Integrable.of_finite.integrableOn)]
      _ ≤ _ := setIntegral_le_integral Integrable.of_finite (Filter.Eventually.of_forall fun ω => sq_nonneg (W ω))
  have hcomp : Bᶜ = {ω | ∀ r ≤ d, |S r ω| ≤ b} := by
    ext ω
    simp [B, not_lt]
  change 1 - (∫ ω, (W ω)^2 ∂μ)/b^2 ≤ μ.real {ω | ∀ r ≤ d, |S r ω| ≤ b}
  rw [← hcomp, measureReal_compl hB, probReal_univ]
  apply sub_le_sub_left
  rw [le_div_iff₀ (sq_pos_of_pos hb), mul_comm]
  exact hsum

open Lean in
run_cmd do
  for decl in #[``walkPrefix, ``finiteWalk_maximal_bound] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
