import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.LocalEvidenceConverse
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The exact uniform-support avoidance bound and the incidence counts for
row trimming and hub revelation. -/

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem completionSample_avoids {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U R : Finset V) (k : ℕ) :
    (completionSample U k).real {S | Disjoint S R} =
      ((U \ R).card.choose k : ℝ)/(U.card.choose k : ℝ) := by
  classical
  rw [completionSample, measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Set.mem_setOf_eq]
  have h : (U.powersetCard k).filter (fun S => Disjoint S R) = (U \ R).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSU,hk⟩, hd⟩
      exact ⟨fun i hi => Finset.mem_sdiff.mpr ⟨hSU hi, fun hr => Finset.disjoint_left.mp hd hi hr⟩, hk⟩
    · rintro ⟨hS,hk⟩
      exact ⟨⟨fun i hi => (Finset.mem_sdiff.mp (hS hi)).1,hk⟩,
        Finset.disjoint_left.mpr (fun i hi => (Finset.mem_sdiff.mp (hS hi)).2)⟩
  rw [h, Finset.card_powersetCard, Finset.card_powersetCard]

private theorem choose_ratio_le_pow {n m k : ℕ} (hn : 0 < n) (hm : m ≤ n) (hk : k ≤ n) :
    (m.choose k : ℝ)/(n.choose k : ℝ) ≤ ((m : ℝ)/n)^k := by
  by_cases h : k ≤ m
  · have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfact (l : ℕ) :
        (l.descFactorial k : ℝ) = (k.factorial : ℝ)*(l.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l k
    have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hf : 0 < (k.factorial : ℝ) := by positivity
    calc
      _ = (m.descFactorial k : ℝ)/(n.descFactorial k : ℝ) := by
        rw [hfact,hfact]
        field_simp
      _ = ∏ j ∈ Finset.range k, ((m-j : ℕ) : ℝ)/((n-j : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
          Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
      _ ≤ ∏ _j ∈ Finset.range k, ((m : ℝ)/n) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
        intro j hj
        have hjk := Finset.mem_range.mp hj
        have hjm : j ≤ m := hjk.le.trans h
        have hjn : j < n := hjk.trans_le hk
        have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
        have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
        have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
        rw [Nat.cast_sub hjm, Nat.cast_sub hjn.le]
        apply (div_le_div_iff₀ (sub_pos.mpr hjn') hn₀).mpr
        nlinarith [mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hm')]
      _ = _ := by simp [div_pow]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_div]
    positivity

/-- A uniform (k)-support avoids a row with probability at most the
independent-sampling exponential estimate, including oversized rows. -/
theorem fullSupport_avoids_le_exp {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (R : Finset (Fin n)) :
    (completionSample Finset.univ k).real {S | Disjoint S R} ≤
      Real.exp (-(k : ℝ)*(R.card : ℝ)/n) := by
  rw [completionSample_avoids, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin]
  have hr : R.card ≤ n := by simpa using R.card_le_univ
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfrac : (((n-R.card : ℕ) : ℝ)/n) = 1-(R.card : ℝ)/n := by
    rw [Nat.cast_sub hr, sub_div, div_self hn₀.ne']
  refine (choose_ratio_le_pow hn (Nat.sub_le _ _) hk).trans ?_
  rw [hfrac]
  calc
    _ ≤ (Real.exp (-(R.card : ℝ)/n))^k := by
      apply pow_le_pow_left₀
      · rw [← hfrac]; positivity
      · simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(R.card : ℝ)/n)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Replace every row exceeding the prescribed cap with the empty row. -/
noncomputable def trimLargeRows {n : ℕ} {Test : Type*} (pool : Test → Finset (Fin n))
    (cap : ℝ) (j : Test) : Finset (Fin n) :=
  if cap < (pool j).card then ∅ else pool j

/-- Reveal exactly those item coordinates appearing in more than (D)
surviving rows. -/
def trimmingHubs {n : ℕ} {Test : Type*} [Fintype Test] (pool : Test → Finset (Fin n))
    (D : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => D < (incidentRows pool i).card

/-- Remove the revealed hubs from every row. -/
def eraseTrimmingHubs {n : ℕ} {Test : Type*} (pool : Test → Finset (Fin n))
    (H : Finset (Fin n)) (j : Test) : Finset (Fin n) := pool j \ H

/-- Trimming preserves the cap, and removing the hubs leaves every degree
at most (D). The printed cardinality bound follows by double counting. -/
theorem trimming_incidence_bounds {n D : ℕ} {Test : Type*} [Fintype Test]
    (pool : Test → Finset (Fin n)) {cap : ℝ} (hcap : 0 ≤ cap) :
    let P := trimLargeRows pool cap
    let H := trimmingHubs P D
    let Q := eraseTrimmingHubs P H
    (∀ j, ((Q j).card : ℝ) ≤ cap) ∧ (∀ j, Q j ⊆ Hᶜ) ∧
    (∀ i, (incidentRows Q i).card ≤ D) ∧
    (∀ i ∈ H, (incidentRows Q i).card = 0) ∧
    (H.card : ℝ)*D ≤ Fintype.card Test * cap := by
  classical
  intro P H Q
  have hP (j : Test) : ((P j).card : ℝ) ≤ cap := by
    unfold P trimLargeRows
    split_ifs with h
    · simpa using hcap
    · exact le_of_not_gt h
  have hQ (j : Test) : Q j ⊆ P j := Finset.sdiff_subset
  have hQH (j : Test) : Q j ⊆ Hᶜ :=
    fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hz (i : Fin n) (hi : i ∈ H) : (incidentRows Q i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun j hj => (Finset.mem_compl.mp (hQH j (Finset.mem_filter.mp hj).2)) hi
  refine ⟨fun j => (by exact_mod_cast Finset.card_le_card (hQ j) : ((Q j).card : ℝ) ≤ (P j).card)
    |>.trans (hP j), hQH, ?_, hz, ?_⟩
  · intro i
    by_cases hi : i ∈ H
    · rw [hz i hi]; exact Nat.zero_le D
    · have hi' : (incidentRows P i).card ≤ D := by simpa [H, trimmingHubs] using hi
      exact (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hQ j (Finset.mem_filter.mp hj).2⟩)).trans hi'
  · calc
      _ = ∑ _i ∈ H, (D : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ H, ((incidentRows P i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact_mod_cast ((Finset.mem_filter.mp hi).2 : D < (incidentRows P i).card).le
      _ ≤ ∑ i : Fin n, ((incidentRows P i).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = ∑ j : Test, ((P j).card : ℝ) := by
        have h := cavityCost_sum P (∅ : Finset (Fin n)) (by simp) (fun _ => 1)
        simpa only [Finset.compl_empty, Finset.sum_const, nsmul_eq_mul, mul_one] using h
      _ ≤ ∑ _j : Test, cap := Finset.sum_le_sum (fun j _ => hP j)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Probability that at least one trimmed row was actually empty under the
uniform defective support. -/
theorem trimmedBigRows_fail_bound {n k : ℕ} (hn : 0 < n) (hk₀ : 0 < k) (hk : k ≤ n)
    {Test : Type*} [Fintype Test] (pool : Test → Finset (Fin n)) :
    let R := Finset.univ.filter (fun j => (4 : ℝ)*n*Real.log n/k < (pool j).card)
    (completionSample Finset.univ k).real {S | ∃ j ∈ R, Disjoint S (pool j)} ≤
      (Fintype.card Test : ℝ)/(n : ℝ)^4 := by
  classical
  intro R
  let P := completionSample (Finset.univ : Finset (Fin n)) k
  let E (j : Test) : Set (Finset (Fin n)) := {S | Disjoint S (pool j)}
  letI : IsProbabilityMeasure P :=
    completionSample_probability (Finset.univ : Finset (Fin n)) (m := k) (by simpa using hk)
  have he : {S | ∃ j ∈ R, Disjoint S (pool j)} = ⋃ j ∈ R, E j := by ext S; simp [E]
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk₀
  rw [he]
  calc
    _ ≤ ∑ j ∈ R, P.real (E j) := measureReal_biUnion_finset_le _ E
    _ ≤ ∑ _j ∈ R, (1 : ℝ)/(n : ℝ)^4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hmul := (div_lt_iff₀ hkpos).mp hj'
      refine (fullSupport_avoids_le_exp hn hk (pool j)).trans ?_
      calc
        _ ≤ Real.exp (-(4*Real.log n)) := by
          apply Real.exp_le_exp.mpr
          apply (div_le_iff₀ hn₀).mpr
          nlinarith [hmul]
        _ = _ := by
          rw [Real.exp_neg, mul_comm (4 : ℝ), Real.exp_mul, Real.exp_log hn₀,
            show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, one_div]
    _ ≤ ∑ _j : Test, (1 : ℝ)/(n : ℝ)^4 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

open Lean in
run_cmd do
  for decl in #[``completionSample_avoids, ``fullSupport_avoids_le_exp, ``trimLargeRows,
      ``trimmingHubs, ``eraseTrimmingHubs, ``trimming_incidence_bounds, ``trimmedBigRows_fail_bound] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
