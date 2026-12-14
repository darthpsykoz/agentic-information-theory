import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

/-! Finite testing inequalities used in the key-length and detection-floor arguments. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Ω : Type*} [Fintype Ω]

/-- The probability of a finite output event. -/
def eventMass (P : ProbDist Ω) (S : Finset Ω) : ℝ := ∑ z ∈ S, P.pmf z

private theorem eventMass_nonneg (P : ProbDist Ω) (S : Finset Ω) : 0 ≤ eventMass P S :=
  Finset.sum_nonneg fun z _ => P.nonneg z

private theorem eventMass_le_one (P : ProbDist Ω) (S : Finset Ω) : eventMass P S ≤ 1 := by
  rw [← P.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => P.nonneg z)

/-- The positive-part representation of the paper's total-variation objective. -/
theorem finiteTV_eq_null_shortfall (R N : ProbDist Ω) :
    finiteTV R.pmf N.pmf = ∑ z, max (N.pmf z - R.pmf z) 0 := by
  unfold finiteTV
  have he (a b : ℝ) : max (b-a) 0 = (|a-b| + (b-a)) / 2 := by
    by_cases h : a ≤ b
    · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, N.sum_one, R.sum_one,
    sub_self, add_zero]

/-- The exact TV versus weighted `L²` comparison in the sparse-composition
lemma, for the true likelihood ratios relative to a full-support reference. -/
theorem finiteTV_le_half_l2_density (F G N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z) :
    finiteTV F.pmf G.pmf ≤
      Real.sqrt (∑ z, N.pmf z * (F.pmf z / N.pmf z - G.pmf z / N.pmf z)^2) / 2 := by
  let t (z : Ω) := F.pmf z / N.pmf z - G.pmf z / N.pmf z
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ N.nonneg
    (g := fun z => N.pmf z * (t z)^2) (fun z => mul_nonneg (N.nonneg z) (sq_nonneg _))
  simp only [Real.sqrt_mul (N.nonneg _), ← mul_assoc, Real.mul_self_sqrt (N.nonneg _),
    Real.sqrt_sq_eq_abs, N.sum_one, Real.sqrt_one, one_mul] at h
  unfold finiteTV
  have he (z : Ω) : |F.pmf z - G.pmf z| = N.pmf z * |t z| := by
    have hmul : N.pmf z * t z = F.pmf z - G.pmf z := by
      dsimp [t]
      rw [mul_sub]
      field_simp [(hN z).ne']
    rw [← hmul, abs_mul, abs_of_nonneg (N.nonneg z)]
  simp_rw [he]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The exact positive-part bound for randomized missed-detection tests
from the detection-floor proof. `ψ` is the rejection probability at an output. -/
theorem randomizedTest_power_excess_le (R N : ProbDist Ω) (ψ : Ω → ℝ)
    (hψ₀ : ∀ z, 0 ≤ ψ z) (hψ₁ : ∀ z, ψ z ≤ 1) {α lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hα : ∑ z, ψ z * N.pmf z ≤ α) :
    (∑ z, ψ z * R.pmf z) - α ≤
      (1 - α) * (1 - lambda) + ∑ z, max (lambda * N.pmf z - R.pmf z) 0 := by
  have hcomp : (1 - α) ≤ ∑ z, (1 - ψ z) * N.pmf z := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, N.sum_one]
    linarith
  have hpoint (z : Ω) :
      (1 - ψ z) * (lambda * N.pmf z - R.pmf z) ≤ max (lambda * N.pmf z - R.pmf z) 0 := by
    have h := mul_le_mul_of_nonneg_left (le_max_left (lambda * N.pmf z - R.pmf z) 0)
      (sub_nonneg.mpr (hψ₁ z))
    exact h.trans (mul_le_of_le_one_left (le_max_right _ _) (by linarith [hψ₀ z]))
  have he : (∑ z, ψ z * R.pmf z) - α = 1 - α - lambda * (∑ z, (1-ψ z) * N.pmf z) +
      ∑ z, (1-ψ z) * (lambda * N.pmf z - R.pmf z) := by
    have ht (z : Ω) : (1-ψ z) * (lambda * N.pmf z - R.pmf z) =
        lambda * ((1-ψ z) * N.pmf z) - (R.pmf z - ψ z * R.pmf z) := by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, R.sum_one]
    ring
  rw [he]
  have htot := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset Ω)) => hpoint z)
  nlinarith only [htot, mul_le_mul_of_nonneg_left hcomp hlambda]

private theorem event_indicator_map [DecidableEq Ω] (P : ProbDist Ω) (S : Finset Ω) (b : Bool) :
    (P.map (fun z => decide (z ∈ S))).pmf b =
      if b then eventMass P S else 1 - eventMass P S := by
  have ht : (P.map (fun z => decide (z ∈ S))).pmf true = eventMass P S := by
    simp only [ProbDist.map, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    simp [eventMass]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have hs := (P.map (fun z => decide (z ∈ S))).sum_one
    rw [Fintype.sum_bool, ht] at hs
    linarith
  · exact ht

/-- Binary data processing in the form used for the moderate-deviation
converse: when the null event probability is at most `exp (-d)`, its
alternative mass pays at least `p*d - h₂(p)` nats of KL. -/
theorem klNats_ge_event_binary (R N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    (S : Finset Ω) (d : ℝ) (hq : eventMass N S ≤ Real.exp (-d)) :
    eventMass R S * d - Real.binEntropy (eventMass R S) ≤ klNats R N := by
  classical
  let p := eventMass R S
  let q := eventMass N S
  have hp₀ : 0 ≤ p := eventMass_nonneg R S
  have hp₁ : p ≤ 1 := eventMass_le_one R S
  have hq₀ : 0 ≤ q := eventMass_nonneg N S
  have hq₁ : q ≤ 1 := eventMass_le_one N S
  have habs : AbsCont R N := fun z h => (hN z).ne' h |>.elim
  have hpos (z : Ω) (hz : z ∈ S) : N.pmf z ≤ q :=
    Finset.single_le_sum (fun j _ => N.nonneg j) hz
  by_cases hp : p = 0
  · change p * d - Real.binEntropy p ≤ klNats R N
    rw [hp, Real.binEntropy_zero, zero_mul, sub_zero]
    exact mul_nonneg (Real.log_nonneg one_le_two) (Bridge.klDivergence_nonneg _ _ habs)
  have hp' : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
  have hq' : 0 < q := by
    by_contra! h
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => (hN z).not_ge ((hpos z hz).trans h)
    exact hp (by simp [p, eventMass, hS])
  have hineq : -Real.log q ≥ d := by
    have hh := Real.log_le_log hq' hq
    rw [Real.log_exp] at hh
    linarith
  let f (z : Ω) : Bool := decide (z ∈ S)
  have hD : klNats (R.map f) (N.map f) ≤ klNats R N :=
    mul_le_mul_of_nonneg_left (Bridge.klDivergence_map_le f R N habs) (Real.log_nonneg one_le_two)
  rw [klNats_eq_sum, Fintype.sum_bool] at hD
  simp only [f, event_indicator_map, Bool.false_eq_true, ite_false, ite_true] at hD
  change _ ≤ klNats R N
  by_cases h1 : p = 1
  · have hD' : -Real.log q ≤ klNats R N := by
      norm_num [show eventMass R S = 1 from h1, one_div, Real.log_inv, q] at hD ⊢
      exact hD
    change p * d - Real.binEntropy p ≤ _
    simpa [h1, Real.binEntropy_one] using hineq.trans hD'
  have hp'' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp₁ h1)
  have hq'' : 0 < 1 - q := by
    by_contra! h
    have hS : S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro z
      by_contra hz
      have hl : q + N.pmf z ≤ 1 := by
        unfold q eventMass
        rw [add_comm, ← Finset.sum_insert hz, ← N.sum_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => N.nonneg a)
      linarith [hN z]
    exact h1 (by simp [p, eventMass, hS, R.sum_one])
  change (if p ≤ 0 then 0 else p * Real.log (p / q)) +
      (if 1 - p ≤ 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) ≤ _ at hD
  rw [ite_eq_right hp''.not_ge, ite_eq_right hp'.not_ge, Real.log_div hp''.ne' hq''.ne',
    Real.log_div hp'.ne' hq'.ne'] at hD
  have hrest : 0 ≤ -(1 - p) * Real.log (1 - q) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hq''.le (by linarith))
  change p * d - Real.binEntropy p ≤ _
  rw [Real.binEntropy, Real.log_inv, Real.log_inv]
  linarith [mul_le_mul_of_nonneg_left hineq hp₀]

/-- The union of the single-codeword likelihood events at threshold
`log (card I) + d`, written as an inequality of finite probabilities. -/
noncomputable def likelihoodUnion {I : Type*} [Fintype I] (Q : I → ProbDist Ω)
    (N : ProbDist Ω) (d : ℝ) : Finset Ω := by
  classical
  exact Finset.univ.filter fun z => ∃ i, (Fintype.card I : ℝ) * Real.exp d * N.pmf z < (Q i).pmf z

/-- The null size of the codeword-likelihood union is at most `exp (-d)`.
This is the finite union bound in the equal-divergence key converse. -/
theorem likelihoodUnion_null_bound {I : Type*} [Fintype I] [Nonempty I]
    (Q : I → ProbDist Ω) (N : ProbDist Ω) (d : ℝ) :
    eventMass N (likelihoodUnion Q N d) ≤ Real.exp (-d) := by
  classical
  let C : ℝ := (Fintype.card I : ℝ) * Real.exp d
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.exp_pos d)
  have hpoint (z : Ω) : (if z ∈ likelihoodUnion Q N d then N.pmf z else 0) ≤
      ∑ i, if C * N.pmf z < (Q i).pmf z then (Q i).pmf z / C else 0 := by
    by_cases hz : z ∈ likelihoodUnion Q N d
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
      change C * N.pmf z < (Q i).pmf z at hi
      rw [ite_eq_left hz]
      have hterm := Finset.single_le_sum
        (f := fun j => if C * N.pmf z < (Q j).pmf z then (Q j).pmf z / C else 0)
        (fun j _ => by split_ifs <;> [exact div_nonneg ((Q j).nonneg z) hC.le; exact le_rfl])
        (Finset.mem_univ i)
      rw [ite_eq_left hi] at hterm
      exact ((le_div_iff₀ hC).mpr (by simpa [mul_comm] using hi.le)).trans hterm
    · rw [ite_eq_right hz]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact div_nonneg ((Q j).nonneg z) hC.le; exact le_rfl]
  unfold eventMass
  have he : (Finset.univ.filter fun z => z ∈ likelihoodUnion Q N d) = likelihoodUnion Q N d := by
    ext z
    simp
  conv_lhs => rw [← he, Finset.sum_filter]
  refine (Finset.sum_le_sum fun z _ => hpoint z).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, ∑ z, (Q i).pmf z / C := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => ?_
      split_ifs <;> [exact le_rfl; exact div_nonneg ((Q i).nonneg z) hC.le]
    _ = Real.exp (-d) := by
      simp_rw [← Finset.sum_div, ProbDist.sum_one]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Real.exp_neg]
      dsimp [C]
      field_simp [(Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card I) :
        (0 : ℝ) < Fintype.card I).ne', Real.exp_ne_zero]

/-- The exact finite KL penalty for mass on the codeword-likelihood union. -/
theorem likelihoodUnion_kl_cost {I : Type*} [Fintype I] [Nonempty I]
    (Q : I → ProbDist Ω) (R N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z) (d : ℝ) :
    let p := eventMass R (likelihoodUnion Q N d)
    p * d - Real.binEntropy p ≤ klNats R N :=
  klNats_ge_event_binary R N hN (likelihoodUnion Q N d) d (likelihoodUnion_null_bound Q N d)

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
