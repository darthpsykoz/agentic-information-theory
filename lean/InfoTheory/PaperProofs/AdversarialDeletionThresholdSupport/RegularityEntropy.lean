import InfoTheory.Bridge.Coding
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityPotentials

/-! Conditional entropy losses of the equal-width refinement in Proposition 3. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

variable {X : Type*} [Fintype X]

/-- A parent law is the equal-weight mixture of its children's laws. -/
noncomputable def dyadicLawMean {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X) : ProbDist X where
  pmf x := (∑ i, (p i).pmf x)/(m : ℝ)
  nonneg x := div_nonneg (Finset.sum_nonneg fun i _ => (p i).nonneg x) (Nat.cast_nonneg m)
  sum_one := by
    rw [← Finset.sum_div,Finset.sum_comm]
    simp only [ProbDist.sum_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'

theorem dyadicLawMean_absCont {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X) (i : Fin m) :
    AbsCont (p i) (dyadicLawMean hm p) := by
  intro x hx
  change (∑ j, (p j).pmf x)/(m : ℝ) = 0 at hx
  have hh := (div_eq_zero_iff.mp hx).resolve_right (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'
  have hb := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (p j).nonneg x) (Finset.mem_univ i)
  exact le_antisymm (hh ▸ hb) ((p i).nonneg x)

private theorem entropy_neg_mul_log (v : ℝ) (hv : 0 ≤ v) : negPLogP v = -v*log2 v := by
  rcases hv.eq_or_lt with rfl | hp
  · simp [negPLogP]
  · simp only [negPLogP, not_le.mpr hp,ite_false]

private theorem dyadicKL_expand {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X) (i : Fin m) :
    klDivergence (p i) (dyadicLawMean hm p) =
      -shannonEntropy (p i) - ∑ x, (p i).pmf x*log2 ((dyadicLawMean hm p).pmf x) := by
  unfold klDivergence shannonEntropy
  rw [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [entropy_neg_mul_log _ ((p i).nonneg x)]
  rcases ((p i).nonneg x).eq_or_lt with hzero | hpos
  · simp only [← hzero,le_refl,ite_true,neg_zero,zero_mul,sub_zero]
  · have hq : 0 < (dyadicLawMean hm p).pmf x := by
      have hq₀ := (dyadicLawMean hm p).nonneg x
      by_contra! hh
      exact hpos.ne' (dyadicLawMean_absCont hm p i x (le_antisymm hh hq₀))
    rw [if_neg (not_le.mpr hpos)]
    unfold log2
    rw [Real.log_div hpos.ne' hq.ne',sub_div]
    ring

/-- The exact entropy loss is the mean of the child-to-parent KL divergences. -/
theorem dyadic_entropy_drop_eq {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X) :
    shannonEntropy (dyadicLawMean hm p) - (∑ i, shannonEntropy (p i))/(m : ℝ) =
      (∑ i, klDivergence (p i) (dyadicLawMean hm p))/(m : ℝ) := by
  simp_rw [dyadicKL_expand]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,sub_div,neg_div,Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hcross : (∑ x, (∑ i, (p i).pmf x)*log2 ((dyadicLawMean hm p).pmf x))/(m : ℝ) =
      -shannonEntropy (dyadicLawMean hm p) := by
    rw [Finset.sum_div,shannonEntropy,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [entropy_neg_mul_log _ ((dyadicLawMean hm p).nonneg x)]
    change ((∑ i, (p i).pmf x)*log2 ((dyadicLawMean hm p).pmf x))/(m : ℝ) =
      -(-((∑ i, (p i).pmf x)/(m : ℝ))*log2 ((dyadicLawMean hm p).pmf x))
    ring
  rw [hcross]
  ring

/-- A single distant child in the label law produces the exact bound used
in the manuscript, even when entropy is measured in bits. -/
theorem dyadic_entropy_drop_ge_tv {m : ℕ} (hm : 0 < m) (p : Fin m → ProbDist X)
    (η : ℝ) (hη : 0 ≤ η) (hs : ∃ i : Fin m, η < tvDistance (p i) (dyadicLawMean hm p)) :
    2*η^2/(m : ℝ) < shannonEntropy (dyadicLawMean hm p) - (∑ i, shannonEntropy (p i))/(m : ℝ) := by
  obtain ⟨i,hi⟩ := hs
  let d := klDivergence (p i) (dyadicLawMean hm p)
  have hK (j : Fin m) : 0 ≤ klDivergence (p j) (dyadicLawMean hm p) :=
    klDivergence_nonneg _ _ (dyadicLawMean_absCont hm p j)
  have hlog : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hD : Real.log 2*d ≤ d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (hK i)
  have hp := pinsker_inequality (p i) (dyadicLawMean hm p) (dyadicLawMean_absCont hm p i)
  have hsq := pow_lt_pow_left₀ hi hη (by decide : 2 ≠ 0)
  have hstrict : 2*η^2 < d := by linarith only [hsq,hp,hD]
  rw [dyadic_entropy_drop_eq hm p]
  exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hm)).mpr
    (hstrict.trans_le (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hK j) (Finset.mem_univ i)))

/-- The entropy of the full label vector is limited by the number of its
coordinates and the alphabet size of each observable label. -/
theorem regularity_labelEntropy_le (a : ℕ) {q : ℕ} (hq : 0 < q)
    (p : ProbDist (Fin a → Fin q)) : shannonEntropy p ≤ (a : ℝ)*log2 (q : ℝ) := by
  letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hh := shannonEntropy_le_log2_card p
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at hh
  unfold log2 at hh ⊢
  rw [Real.log_pow,mul_div_assoc] at hh
  exact hh

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
