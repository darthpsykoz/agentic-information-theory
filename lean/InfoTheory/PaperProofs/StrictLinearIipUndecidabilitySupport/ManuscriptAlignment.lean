import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.VamosBounds
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.FanoBounds

/-! Exact formulations of the numbered comparisons and their published premise. -/

open Set

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- Weak validity is co-r.e. This is the single-atom specialization of
Abo Khamis, Kolaitis, Ngo and Suciu, *Decision Problems in Information Theory*,
published ICALP 2020 version, Theorem 7 (AEBIC for a monotone Boolean formula).
The coefficients in `IIP` use the equivalent bit-mask encoding of entropy coordinates. -/
def AboKhamisWeakValidity : Prop := CoREPred IIP

/-- The statement of Lemma 1, including a strictly positive integral multiplier. -/
theorem dualCone_trichotomy {n : ℕ} (hn : 0 < n) (c : Vector n) :
    (c ∈ interior (dual n) ↔ 0 < support c) ∧
    (0 < support c ↔ ∃ k : ℕ, 0 < k ∧ (k : ℝ) • c - topCoord n ∈ dual n) ∧
    (c ∈ frontier (dual n) ↔ support c = 0) ∧
    (c ∉ dual n ↔ support c < 0) := by
  refine ⟨interior_iff_support_pos hn, ?_, frontier_iff_support_zero hn,
    not_mem_dual_iff_support_neg hn⟩
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := (support_pos_iff_penalty hn).mp hc
    refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
    rintro rfl
    obtain ⟨h, hh⟩ := slice_nonempty hn
    have hbad := mem_dual_iff_slice.mp hk h hh
    simp only [pairing_sub_left, pairing_smul_left, Nat.cast_zero, zero_mul, pairing_topCoord,
      hh.2, zero_sub] at hbad
    linarith only [hbad]
  · rintro ⟨k, _, hk⟩
    exact (support_pos_iff_penalty hn).mpr ⟨k, hk⟩

/-- The penalty test in Theorem 3(a), on its printed Shannon antecedent domain. -/
theorem ACII_iff_manuscript_penalties (c : ConditionalCode) (hP : IsShannonCode c.antecedent) :
    (ACII c ↔ ∀ m : ℕ, 0 < m → ∃ k, IIP (c.combine m k)) ∧
    (ACII c ↔ ∀ m : ℕ, 0 < m → ∃ k, SIIP (c.combine m k)) := by
  have hvalid : IIP c.antecedent := (weak_iff_dual _).2 (shannonDual_subset_dual _ hP)
  obtain ⟨hWeak, hStrict⟩ := ACIIConclusion_iff_penalties c hvalid
  have hdomain : ACII c ↔ ACIIConclusion c := ⟨And.right, fun h => ⟨hP, h⟩⟩
  have hshift (f : ℕ → Prop) : (∀ m : ℕ, f (m + 1)) ↔ ∀ m : ℕ, 0 < m → f m := by
    constructor
    · intro hf m hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact hf m
    · intro hf m
      exact hf (m+1) (Nat.succ_pos m)
  exact ⟨hdomain.trans (hWeak.trans (hshift fun m => ∃ k : ℕ, IIP (c.combine m k))),
    hdomain.trans (hStrict.trans (hshift fun m => ∃ k : ℕ, SIIP (c.combine m k)))⟩

/-- The unrelativized hierarchy bound in Theorem 3(b) uses the published
weak-validity result, supplied here as an explicit premise. -/
theorem strict_sigmaTwo_of_ICALP2020 (hWeak : AboKhamisWeakValidity) : SigmaTwo SIIP :=
  strict_sigmaTwo hWeak

/-- The six core uniform conditions with the same explicit published premise. -/
theorem strict_hierarchy_six_way_of_ICALP2020 (hWeak : AboKhamisWeakValidity) :
    (REPred SIIP ↔ CoREPred AMEM) ∧
    (REPred SIIP ↔ CompleteRESystem) ∧
    (REPred SIIP ↔ UniformRationalSupportApproximation) ∧
    (REPred SIIP ↔ UniformHausdorffApproximation) ∧
    (REPred SIIP ↔ OffBoundaryDecision) :=
  strict_hierarchy_six_way hWeak

/-- The six core effective conditions of Theorem 3(c), for weak validity in
the same input encoding used by the paper-proof module. -/
theorem six_way_collapse_of_weak_computable (h : ComputablePred IIP) :
    REPred SIIP ∧ CoREPred AMEM ∧ CompleteRESystem ∧ UniformRationalSupportApproximation ∧
      UniformHausdorffApproximation ∧ OffBoundaryDecision := by
  have hS := strict_re_of_weak_computable h
  obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := strict_hierarchy_six_way h.not.to_re
  exact ⟨hS, h₂.mp hS, h₃.mp hS, h₄.mp hS, h₅.mp hS, h₆.mp hS⟩

/-- A rank-zero input follows the degenerate branch of Theorem 2(b). -/
theorem zero_rank_almostEntropic {n : ℕ} (M : Matroid (Fin n))
    (h : matroidRank M Finset.univ = 0) :
    InfoTheory.InAlmostEntropicCone n (matroidRank M) := by
  rw [polymatroid_zero_of_top_zero (matroidRank_polymatroid M) h]
  exact almostEntropic_zero n

/-- A Shannon row is elemental if the top conditional entropy removes one
coordinate, or both parts of a submodular pair differ from the intersection
by exactly one coordinate. -/
def ShannonRow.elemental (r : ShannonRow) : Bool :=
  match r with
  | .monotone a => (InfoTheory.Problems.LinearInformationInequalityDecidability.maskSubset 8 a).card == 7
  | .submodular a b =>
    let X := InfoTheory.Problems.LinearInformationInequalityDecidability.maskSubset 8 a
    let Y := InfoTheory.Problems.LinearInformationInequalityDecidability.maskSubset 8 b
    ((X \ Y).card == 1) && ((Y \ X).card == 1)

/-- All 207 rows in the published certificate are elemental. -/
theorem vamosCertificate_rows_elemental : ∀ p ∈ vamosCertificate, p.2.elemental = true := by
  have h : (vamosCertificate.all fun p => p.2.elemental) = true := by decide +kernel
  exact List.all_eq_true.mp h

/-- The exact base and line counts of the Fano and non-Fano examples. -/
theorem fano_certificate_counts : (fanoBases false).card = 28 ∧ (fanoFlats false).card = 7 ∧
    (fanoBases true).card = 29 ∧ (fanoFlats true).card = 6 := by decide +kernel

/-- The exact integer norm of the Vamós penalty, after collecting equal coordinates. -/
theorem vamos_coeffL1 : coeffL1 vamosCoefficients = 465 := by
  have h : (∑ S : Finset (Fin 8), (vamosCoefficientsInt S).natAbs) = 465 := by decide +kernel
  have hc : ((∑ S : Finset (Fin 8), (vamosCoefficientsInt S).natAbs : ℕ) : ℝ) = 465 := by
    exact_mod_cast h
  simpa only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs, coeffL1, vamosCoefficients] using hc

/-- The valid penalty at 12 bounds the smallest positive integral multiplier. -/
theorem vamos_ceiling_penalty_bound : ⌈1 / support vamosCoefficients⌉₊ ≤ 12 := by
  have hpos : 0 < support vamosCoefficients := by linarith [vamos_support_lower]
  apply Nat.ceil_le.mpr
  norm_num only [Nat.cast_ofNat]
  exact (div_le_iff₀ hpos).mpr (by linarith [vamos_support_lower])

end InfoTheory.PaperProofs.StrictLinearIipUndecidability
