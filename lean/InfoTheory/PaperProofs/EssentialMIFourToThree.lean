import InfoTheory.PaperProofs.EssentialMIFourToThreeSupport.Scalar
import InfoTheory.PaperProofs.EssentialMIFourToThreeSupport.Claim2
import InfoTheory.PaperProofs.EssentialMISecondOrder

/-!
# Essential average mutual information: the four-to-three lower bound

For Abu-Mostafa's retention constant `essentialAvgMI N M` (the constant
`a(N, M)` of *Essential Average Mutual Information*, in Cover and Gopinath,
eds., 1987), this file formalizes the lower bound

  `25 / 42 ≤ a(4, 3)`,

i.e. on four observation letters some three-cell quantizer always retains
at least the fraction `25/42 = 0.595238...` of the mutual information.
The theorem is stated for the frozen definition, whose target alphabet
is `Fin 3`; the underlying argument (pair-merge averaging) applies to
any finite target alphabet, but that generality is not formalized here.
Together with the rare-event upper bound
`a(4, 3) ≤ 0.6394410098...` recorded in the attempt log, this brackets
the exact constant, which remains open.

The argument is the one from the 2026-12-07 codex attempt
(`attempts/essential-average-mutual-information/2026-12-07-codex-scheduled.md`,
section "Four-to-three lower bound"), which was previously unverified and
had no Lean formalization; this file is that formalization, specialized
to `n = 4`.  The optimum quantizer is a single pair merge.  Averaging the
six pair merges with weights `w_R = (3 + 8 p_R) / 42` (interpolating
uniform and mass-proportional pair sampling, parameter `b = 4/7`), the
singleton contributions lose a penalty proportional to `∑ p_i J_i`, and
the pooled contributions repay exactly that penalty: complementary pairs
are handled by the scalar inequality of Claim 1
(`EssentialMIFourToThreeSupport/Scalar.lean`), and the resulting
squared-deviation sum is converted back by Claim 2
(`EssentialMIFourToThreeSupport/Claim2.lean`).  The retained
fraction is `(1 - b) / 2 + b * (2 / 3) = 25 / 42` at `b = 4 / 7`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFourToThree

open InfoTheory
open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation
open InfoTheory.PaperProofs.EssentialMIFixedReduction

/-! ## Assembly for a strictly positive law on `Fin 4 × Fin 3` -/

/-- Posterior `P(S = i | C = c)`. -/
private noncomputable def postProb (P : ProbDist (Fin 4 × Fin 3))
    (i : Fin 4) (c : Fin 3) : ℝ :=
  P.pmf (i, c) / P.snd.pmf c

/-- Observation mass of a set of rows. -/
private noncomputable def pairMass (P : ProbDist (Fin 4 × Fin 3))
    (R : Finset (Fin 4)) : ℝ :=
  ∑ i ∈ R, P.fst.pmf i

/-- Merge weight `w_R = (3 + 8 p_R) / 42` (the `b = 4/7` interpolation
between uniform and mass-proportional pair sampling). -/
private noncomputable def pairWeight (P : ProbDist (Fin 4 × Fin 3))
    (R : Finset (Fin 4)) : ℝ :=
  (3 + 8 * pairMass P R) / 42

/-- Information retained by merging the rows of `R`: pooled contribution
plus the singleton contributions outside `R` (nats). -/
private noncomputable def retainedInfo (P : ProbDist (Fin 4 × Fin 3))
    (R : Finset (Fin 4)) : ℝ :=
  pooledContribution P R + ∑ i ∈ Rᶜ, rowContribution P i

private lemma rowContribution_eq_sum_post (P : ProbDist (Fin 4 × Fin 3))
    (hr : ∀ c, 0 < P.snd.pmf c) (i : Fin 4) :
    rowContribution P i =
      ∑ c, P.snd.pmf c * klKernel (postProb P i c) (P.fst.pmf i) := by
  unfold rowContribution
  apply Finset.sum_congr rfl
  intro c _
  have h1 : P.pmf (i, c) = P.snd.pmf c * postProb P i c := by
    unfold postProb
    field_simp [(hr c).ne']
  have h2 : P.fst.pmf i * P.snd.pmf c = P.snd.pmf c * P.fst.pmf i := by ring
  rw [h1, h2, klKernel_scale _ _ (hr c)]

private lemma pooled_eq_sum_post (P : ProbDist (Fin 4 × Fin 3))
    (hr : ∀ c, 0 < P.snd.pmf c) (R : Finset (Fin 4)) :
    pooledContribution P R =
      ∑ c, P.snd.pmf c *
        klKernel ((∑ i ∈ R, P.pmf (i, c)) / P.snd.pmf c) (pairMass P R) := by
  unfold pooledContribution pairMass
  apply Finset.sum_congr rfl
  intro c _
  have h1 : (∑ i ∈ R, P.pmf (i, c)) =
      P.snd.pmf c * ((∑ i ∈ R, P.pmf (i, c)) / P.snd.pmf c) := by
    field_simp [(hr c).ne']
  have h2 : (∑ i ∈ R, P.fst.pmf i) * P.snd.pmf c =
      P.snd.pmf c * (∑ i ∈ R, P.fst.pmf i) := by ring
  conv_lhs => rw [h1, h2]
  rw [klKernel_scale _ _ (hr c)]

/-- Claim 1 summed over target letters for one complementary pair of row
sets: the weighted pooled contributions dominate `(1/3) ∑_c r_c (d_R^c)^2`. -/
private lemma pair_pooled_bound (P : ProbDist (Fin 4 × Fin 3))
    (hP : ∀ xy, 0 < P.pmf xy) (R : Finset (Fin 4))
    (hR : R.Nonempty) (hRc : Rᶜ.Nonempty) :
    ∑ c, (P.snd.pmf c / 3) *
        ((∑ i ∈ R, P.pmf (i, c)) / P.snd.pmf c - pairMass P R) ^ 2 ≤
      pairWeight P R * pooledContribution P R +
        pairWeight P Rᶜ * pooledContribution P Rᶜ := by
  have hp : ∀ i, 0 < P.fst.pmf i :=
    fun i => Finset.sum_pos (fun j _ => hP (i, j)) Finset.univ_nonempty
  have hr : ∀ c, 0 < P.snd.pmf c :=
    fun c => Finset.sum_pos (fun i _ => hP (i, c)) Finset.univ_nonempty
  have hpR : 0 < pairMass P R :=
    Finset.sum_pos (fun i _ => hp i) hR
  have hpRc : 0 < pairMass P Rᶜ :=
    Finset.sum_pos (fun i _ => hp i) hRc
  have hmass : pairMass P R + pairMass P Rᶜ = 1 := by
    unfold pairMass
    rw [Finset.sum_add_sum_compl]
    exact P.fst.sum_one
  have hpR1 : pairMass P R < 1 := by linarith
  have hpRc_eq : pairMass P Rᶜ = 1 - pairMass P R := by linarith
  rw [pooled_eq_sum_post P hr R, pooled_eq_sum_post P hr Rᶜ,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  set qR : ℝ := (∑ i ∈ R, P.pmf (i, c)) / P.snd.pmf c with hqR
  have hq0 : 0 ≤ qR :=
    div_nonneg (Finset.sum_nonneg fun i _ => P.nonneg (i, c)) (hr c).le
  have hle : (∑ i ∈ R, P.pmf (i, c)) ≤ P.snd.pmf c := by
    have hsumc : (∑ i, P.pmf (i, c)) = P.snd.pmf c := rfl
    rw [← hsumc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun i _ _ => P.nonneg (i, c))
  have hq1 : qR ≤ 1 := (div_le_one (hr c)).mpr hle
  have hqRc : (∑ i ∈ Rᶜ, P.pmf (i, c)) / P.snd.pmf c = 1 - qR := by
    have hsumc : (∑ i ∈ R, P.pmf (i, c)) + (∑ i ∈ Rᶜ, P.pmf (i, c)) =
        P.snd.pmf c := by
      have h := Finset.sum_add_sum_compl R (fun i => P.pmf (i, c))
      exact h
    have hcompl_eq : (∑ i ∈ Rᶜ, P.pmf (i, c)) =
        P.snd.pmf c - (∑ i ∈ R, P.pmf (i, c)) := by linarith
    rw [hcompl_eq, sub_div, div_self (hr c).ne']
  have hclaim := claim1_b47 (p := pairMass P R) (q := qR) hpR hpR1 hq0 hq1
  have hclaim' : (qR - pairMass P R) ^ 2 ≤
      (3 / 14 + 4 * pairMass P R / 7) * klKernel qR (pairMass P R) +
        (1 - (3 / 14 + 4 * pairMass P R / 7)) *
          klKernel (1 - qR) (1 - pairMass P R) := hclaim
  have hmul := mul_le_mul_of_nonneg_left hclaim'
    (show (0 : ℝ) ≤ P.snd.pmf c / 3 from div_nonneg (hr c).le (by norm_num))
  have hwR : pairWeight P R = (3 / 14 + 4 * pairMass P R / 7) / 3 := by
    unfold pairWeight; ring
  have hwRc : pairWeight P Rᶜ =
      (1 - (3 / 14 + 4 * pairMass P R / 7)) / 3 := by
    unfold pairWeight
    rw [hpRc_eq]; ring
  rw [hwR, hwRc, hqRc, hpRc_eq]
  linarith [hmul]

/-- Positive-law four-to-three retention: some pair merge loses at most
the fraction `17/42` of the mutual information. -/
theorem positive_four_three_loss (P : ProbDist (Fin 4 × Fin 3))
    (hP : ∀ xy, 0 < P.pmf xy) :
    ∃ f : Fin 4 → Fin 3,
      mutualInfo P - mutualInfo (P.map (fun xy => (f xy.1, xy.2))) ≤
        17 / 42 * mutualInfo P := by
  classical
  have hp : ∀ i, 0 < P.fst.pmf i :=
    fun i => Finset.sum_pos (fun j _ => hP (i, j)) Finset.univ_nonempty
  have hr : ∀ c, 0 < P.snd.pmf c :=
    fun c => Finset.sum_pos (fun i _ => hP (i, c)) Finset.univ_nonempty
  have hJ : ∀ i, rowContribution P i =
      ∑ c, P.snd.pmf c * klKernel (postProb P i c) (P.fst.pmf i) :=
    fun i => rowContribution_eq_sum_post P hr i
  have hpost_sum : ∀ c, ∑ i, postProb P i c = 1 := by
    intro c
    unfold postProb
    rw [← Finset.sum_div]
    have hsumc : (∑ i, P.pmf (i, c)) = P.snd.pmf c := rfl
    rw [hsumc, div_self (hr c).ne']
  have hclaim2 : ∀ c,
      ∑ i, P.fst.pmf i * klKernel (postProb P i c) (P.fst.pmf i) ≤
        7 / 8 * ∑ i, (postProb P i c - P.fst.pmf i) ^ 2 :=
    fun c => claim2_four hp
      (fun i => div_nonneg (P.nonneg (i, c)) (hr c).le)
      P.fst.sum_one (hpost_sum c)
  -- Complementary pairings.
  have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have hc03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  have hc12 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
  have hc13 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  have hc23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
  have hpair1 := pair_pooled_bound P hP {0, 1} (by decide) (by decide)
  rw [hc01] at hpair1
  have hpair2 := pair_pooled_bound P hP {0, 2} (by decide) (by decide)
  rw [hc02] at hpair2
  have hpair3 := pair_pooled_bound P hP {0, 3} (by decide) (by decide)
  rw [hc03] at hpair3
  -- Per-letter identity and Claim 2, summed over letters.
  have hper : ∀ c, (8 / 21) * (P.snd.pmf c *
        ∑ i, P.fst.pmf i * klKernel (postProb P i c) (P.fst.pmf i)) ≤
      (P.snd.pmf c / 3) *
        (((∑ i ∈ ({0, 1} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 1}) ^ 2 +
         ((∑ i ∈ ({0, 2} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 2}) ^ 2 +
         ((∑ i ∈ ({0, 3} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 3}) ^ 2) := by
    intro c
    have hd01 : (∑ i ∈ ({0, 1} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
          pairMass P {0, 1} =
        (postProb P 0 c - P.fst.pmf 0) + (postProb P 1 c - P.fst.pmf 1) := by
      unfold postProb pairMass
      simp
      rw [add_div]
      ring
    have hd02 : (∑ i ∈ ({0, 2} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
          pairMass P {0, 2} =
        (postProb P 0 c - P.fst.pmf 0) + (postProb P 2 c - P.fst.pmf 2) := by
      unfold postProb pairMass
      simp
      rw [add_div]
      ring
    have hd03 : (∑ i ∈ ({0, 3} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
          pairMass P {0, 3} =
        (postProb P 0 c - P.fst.pmf 0) + (postProb P 3 c - P.fst.pmf 3) := by
      unfold postProb pairMass
      simp
      rw [add_div]
      ring
    have hdsum : (postProb P 0 c - P.fst.pmf 0) + (postProb P 1 c - P.fst.pmf 1) +
        (postProb P 2 c - P.fst.pmf 2) + (postProb P 3 c - P.fst.pmf 3) = 0 := by
      have h1 := hpost_sum c
      have h2 := P.fst.sum_one
      rw [Fin.sum_univ_four] at h1 h2
      linarith
    have hident :
        ((postProb P 0 c - P.fst.pmf 0) + (postProb P 1 c - P.fst.pmf 1)) ^ 2 +
        ((postProb P 0 c - P.fst.pmf 0) + (postProb P 2 c - P.fst.pmf 2)) ^ 2 +
        ((postProb P 0 c - P.fst.pmf 0) + (postProb P 3 c - P.fst.pmf 3)) ^ 2 =
        ∑ i, (postProb P i c - P.fst.pmf i) ^ 2 := by
      rw [Fin.sum_univ_four]
      linear_combination 2 * (postProb P 0 c - P.fst.pmf 0) * hdsum
    rw [hd01, hd02, hd03, hident]
    have hmul := mul_le_mul_of_nonneg_left (hclaim2 c)
      (show (0 : ℝ) ≤ P.snd.pmf c / 3 from div_nonneg (hr c).le (by norm_num))
    nlinarith [hmul, hr c]
  have hswap : ∑ c, P.snd.pmf c *
        ∑ i, P.fst.pmf i * klKernel (postProb P i c) (P.fst.pmf i) =
      ∑ i, P.fst.pmf i * rowContribution P i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hJ i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hpool : (8 / 21) * ∑ i, P.fst.pmf i * rowContribution P i ≤
      pairWeight P {0, 1} * pooledContribution P {0, 1} +
      pairWeight P {2, 3} * pooledContribution P {2, 3} +
      (pairWeight P {0, 2} * pooledContribution P {0, 2} +
       pairWeight P {1, 3} * pooledContribution P {1, 3}) +
      (pairWeight P {0, 3} * pooledContribution P {0, 3} +
       pairWeight P {1, 2} * pooledContribution P {1, 2}) := by
    have step2 : ∑ c, (8 / 21) * (P.snd.pmf c *
          ∑ i, P.fst.pmf i * klKernel (postProb P i c) (P.fst.pmf i)) ≤
        ∑ c, (P.snd.pmf c / 3) *
          (((∑ i ∈ ({0, 1} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 1}) ^ 2 +
           ((∑ i ∈ ({0, 2} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 2}) ^ 2 +
           ((∑ i ∈ ({0, 3} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 3}) ^ 2) :=
      Finset.sum_le_sum fun c _ => hper c
    have step3 : ∑ c, (P.snd.pmf c / 3) *
          (((∑ i ∈ ({0, 1} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 1}) ^ 2 +
           ((∑ i ∈ ({0, 2} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 2}) ^ 2 +
           ((∑ i ∈ ({0, 3} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
              pairMass P {0, 3}) ^ 2) =
        (∑ c, (P.snd.pmf c / 3) *
          ((∑ i ∈ ({0, 1} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 1}) ^ 2) +
        (∑ c, (P.snd.pmf c / 3) *
          ((∑ i ∈ ({0, 2} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 2}) ^ 2) +
        (∑ c, (P.snd.pmf c / 3) *
          ((∑ i ∈ ({0, 3} : Finset (Fin 4)), P.pmf (i, c)) / P.snd.pmf c -
            pairMass P {0, 3}) ^ 2) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← hswap, Finset.mul_sum]
    linarith [step2, step3, hpair1, hpair2, hpair3]
  -- Singleton part of the weighted average.
  have hsing :
      pairWeight P {0, 1} * (∑ i ∈ ({0, 1} : Finset (Fin 4))ᶜ, rowContribution P i) +
      pairWeight P {0, 2} * (∑ i ∈ ({0, 2} : Finset (Fin 4))ᶜ, rowContribution P i) +
      pairWeight P {0, 3} * (∑ i ∈ ({0, 3} : Finset (Fin 4))ᶜ, rowContribution P i) +
      pairWeight P {1, 2} * (∑ i ∈ ({1, 2} : Finset (Fin 4))ᶜ, rowContribution P i) +
      pairWeight P {1, 3} * (∑ i ∈ ({1, 3} : Finset (Fin 4))ᶜ, rowContribution P i) +
      pairWeight P {2, 3} * (∑ i ∈ ({2, 3} : Finset (Fin 4))ᶜ, rowContribution P i) =
      ∑ i, ((25 - 16 * P.fst.pmf i) / 42) * rowContribution P i := by
    have hpsum4 : P.fst.pmf 0 + P.fst.pmf 1 + P.fst.pmf 2 + P.fst.pmf 3 = 1 := by
      have h := P.fst.sum_one
      rwa [Fin.sum_univ_four] at h
    rw [Fin.sum_univ_four]
    simp only [pairWeight, pairMass, hc01, hc02, hc03, hc12, hc13, hc23]
    simp
    linear_combination (8 / 21) * (rowContribution P 0 + rowContribution P 1 +
      rowContribution P 2 + rowContribution P 3) * hpsum4
  have heq : (8 / 21) * ∑ i, P.fst.pmf i * rowContribution P i +
        ∑ i, ((25 - 16 * P.fst.pmf i) / 42) * rowContribution P i =
      25 / 42 * ∑ i, rowContribution P i := by
    simp only [Fin.sum_univ_four]
    ring
  have hsplit6 :
      pairWeight P {0, 1} * retainedInfo P {0, 1} +
      pairWeight P {0, 2} * retainedInfo P {0, 2} +
      pairWeight P {0, 3} * retainedInfo P {0, 3} +
      pairWeight P {1, 2} * retainedInfo P {1, 2} +
      pairWeight P {1, 3} * retainedInfo P {1, 3} +
      pairWeight P {2, 3} * retainedInfo P {2, 3} =
      (pairWeight P {0, 1} * pooledContribution P {0, 1} +
       pairWeight P {2, 3} * pooledContribution P {2, 3} +
       (pairWeight P {0, 2} * pooledContribution P {0, 2} +
        pairWeight P {1, 3} * pooledContribution P {1, 3}) +
       (pairWeight P {0, 3} * pooledContribution P {0, 3} +
        pairWeight P {1, 2} * pooledContribution P {1, 2})) +
      (pairWeight P {0, 1} * (∑ i ∈ ({0, 1} : Finset (Fin 4))ᶜ, rowContribution P i) +
       pairWeight P {0, 2} * (∑ i ∈ ({0, 2} : Finset (Fin 4))ᶜ, rowContribution P i) +
       pairWeight P {0, 3} * (∑ i ∈ ({0, 3} : Finset (Fin 4))ᶜ, rowContribution P i) +
       pairWeight P {1, 2} * (∑ i ∈ ({1, 2} : Finset (Fin 4))ᶜ, rowContribution P i) +
       pairWeight P {1, 3} * (∑ i ∈ ({1, 3} : Finset (Fin 4))ᶜ, rowContribution P i) +
       pairWeight P {2, 3} * (∑ i ∈ ({2, 3} : Finset (Fin 4))ᶜ, rowContribution P i)) := by
    simp only [retainedInfo]
    ring
  have htotal : 25 / 42 * ∑ i, rowContribution P i ≤
      pairWeight P {0, 1} * retainedInfo P {0, 1} +
      pairWeight P {0, 2} * retainedInfo P {0, 2} +
      pairWeight P {0, 3} * retainedInfo P {0, 3} +
      pairWeight P {1, 2} * retainedInfo P {1, 2} +
      pairWeight P {1, 3} * retainedInfo P {1, 3} +
      pairWeight P {2, 3} * retainedInfo P {2, 3} := by
    linarith [hpool, hsing, heq, hsplit6]
  have hw_pos : ∀ R : Finset (Fin 4), R.Nonempty → 0 < pairWeight P R := by
    intro R hR
    unfold pairWeight pairMass
    have hpos : 0 < ∑ i ∈ R, P.fst.pmf i :=
      Finset.sum_pos (fun i _ => hp i) hR
    positivity
  have hw_sum :
      pairWeight P {0, 1} + pairWeight P {0, 2} + pairWeight P {0, 3} +
      pairWeight P {1, 2} + pairWeight P {1, 3} + pairWeight P {2, 3} = 1 := by
    have hpsum4 : P.fst.pmf 0 + P.fst.pmf 1 + P.fst.pmf 2 + P.fst.pmf 3 = 1 := by
      have h := P.fst.sum_one
      rwa [Fin.sum_univ_four] at h
    simp only [pairWeight, pairMass]
    simp
    linarith
  -- A good pair exists by weighted averaging over the six pairs.
  set w : Fin 6 → ℝ := ![pairWeight P {0, 1}, pairWeight P {0, 2},
    pairWeight P {0, 3}, pairWeight P {1, 2}, pairWeight P {1, 3},
    pairWeight P {2, 3}] with hw
  set ret : Fin 6 → ℝ := ![retainedInfo P {0, 1}, retainedInfo P {0, 2},
    retainedInfo P {0, 3}, retainedInfo P {1, 2}, retainedInfo P {1, 3},
    retainedInfo P {2, 3}] with hret
  have hwsum6 : ∑ i, w i = 1 := by
    simp [hw, Fin.sum_univ_succ]
    linarith [hw_sum]
  have htot6 : 25 / 42 * ∑ i, rowContribution P i ≤ ∑ i, w i * ret i := by
    have hexp : ∑ i, w i * ret i =
        pairWeight P {0, 1} * retainedInfo P {0, 1} +
        pairWeight P {0, 2} * retainedInfo P {0, 2} +
        pairWeight P {0, 3} * retainedInfo P {0, 3} +
        pairWeight P {1, 2} * retainedInfo P {1, 2} +
        pairWeight P {1, 3} * retainedInfo P {1, 3} +
        pairWeight P {2, 3} * retainedInfo P {2, 3} := by
      simp [hw, hret, Fin.sum_univ_succ]
      ring
    rw [hexp]
    exact htotal
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Fin 6)))
    (f := fun i => w i * (25 / 42 * ∑ j, rowContribution P j))
    (g := fun i => w i * ret i)
    Finset.univ_nonempty
    (by rw [← Finset.sum_mul, hwsum6, one_mul]; exact htot6)
  have hwpos : ∀ i, 0 < w i := by
    intro i
    fin_cases i <;> simp [hw] <;> apply hw_pos <;> decide
  have hret_i : 25 / 42 * ∑ j, rowContribution P j ≤ ret i :=
    le_of_mul_le_mul_left hi (hwpos i)
  -- Turn a good pair into a quantizer.
  have quant_of_pair : ∀ R : Finset (Fin 4), R.card = 2 →
      25 / 42 * ∑ j, rowContribution P j ≤ retainedInfo P R →
      ∃ f : Fin 4 → Fin 3,
        mutualInfo P - mutualInfo (P.map (fun xy => (f xy.1, xy.2))) ≤
          17 / 42 * mutualInfo P := by
    intro R hcard hretR
    obtain ⟨f, -, hf⟩ := exists_single_merge_quantizer P R (show R.card = 1 + 1 by omega)
    refine ⟨f, ?_⟩
    have hloss := singleMergeLoss_eq_contributions P hp hr R
      (Finset.card_pos.mp (by omega))
    rw [hloss] at hf
    have hsplitJ : (∑ j ∈ R, rowContribution P j) +
        (∑ j ∈ Rᶜ, rowContribution P j) = ∑ j, rowContribution P j :=
      Finset.sum_add_sum_compl R _
    have htotJ : ∑ j, rowContribution P j = Real.log 2 * mutualInfo P :=
      (mutualInfo_eq_sum_rowContribution P).symm
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    apply le_of_mul_le_mul_left _ hlog
    rw [hf]
    unfold retainedInfo at hretR
    linarith [hretR, hsplitJ, htotJ]
  fin_cases i <;> simp [hret] at hret_i
  · exact quant_of_pair {0, 1} (by decide) hret_i
  · exact quant_of_pair {0, 2} (by decide) hret_i
  · exact quant_of_pair {0, 3} (by decide) hret_i
  · exact quant_of_pair {1, 2} (by decide) hret_i
  · exact quant_of_pair {1, 3} (by decide) hret_i
  · exact quant_of_pair {2, 3} (by decide) hret_i

/-- Four-to-three retention for every law with positive information. -/
theorem bestQuantizerRatio_four_three_ge (P : ProbDist (Fin 4 × Fin 3))
    (hI : 0 < mutualInfo P) :
    25 / 42 ≤ bestQuantizerRatio P := by
  have : Nonempty (Fin 4 × Fin 3) := ⟨(0, 0)⟩
  obtain ⟨f, -, hf⟩ := exists_quantizer_bound_of_positive_pmf
    (Finset.univ : Finset (Fin 4 → Fin 3)) (17 / 42) P hI
    (fun Q hQ _ => by
      obtain ⟨f, hf⟩ := positive_four_three_loss Q hQ
      exact ⟨f, Finset.mem_univ _, hf⟩)
  have hopt : quantizedInfo P f / mutualInfo P ≤ bestQuantizerRatio P := by
    unfold bestQuantizerRatio
    exact div_le_div_of_nonneg_right (le_ciSup (bddAbove_range_quantizedInfo P) f) hI.le
  refine le_trans ?_ hopt
  change mutualInfo P - quantizedInfo P f ≤ 17 / 42 * mutualInfo P at hf
  rw [le_div_iff₀ hI]
  linarith

/-- **Lower bound for Abu-Mostafa's constant at `(4, 3)`**: some three-cell
quantizer always retains at least `25/42` of the mutual information on four
observation letters, i.e. `25/42 ≤ a(4, 3)`. -/
theorem essentialAvgMI_four_three_ge : 25 / 42 ≤ essentialAvgMI 4 3 := by
  apply le_csInf (ratioSet_nonempty (by norm_num) (by norm_num))
  rintro _ ⟨P, hI, rfl⟩
  exact bestQuantizerRatio_four_three_ge P hI

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``positive_four_three_loss, ``bestQuantizerRatio_four_three_ge,
      ``essentialAvgMI_four_three_ge] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end InfoTheory.PaperProofs.EssentialMIFourToThree
