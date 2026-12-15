import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.AlphabetProjection
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiPrepare
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiAssemble
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiRealize
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiStamp
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiGrid
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClassWord
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClass
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiLength
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiShift
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MiddleRegularity
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectLayout
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiFineAccounting
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSignatureCount
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClock
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSchedule
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.OperationalRate
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.NestedPairing
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversal
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PhaseExcess
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PrefixShortening
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.TwoEndedScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityPotentials
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairExtraction
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairDirect
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarking
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarkConcentration
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairLeaderPlan
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversalMean
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairPrefixPlan
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairReverse
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedAveraging
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedParameters
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairPrefixMarkLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedFull
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockComplete
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairRegularSignature
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityException
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLabelLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityEvent
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLabelEvent
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDyadicSelection
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityFull
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SubintervalDeficit
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignatureCount
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignaturePigeonhole
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMain
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectActual
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairUniqueShortening

/-! Scalar checks for the single-ended and two-ended adversarial deletion converses. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The dyadic middle fraction in the binary fixed-list theorem. -/
noncomputable def middleFraction (j : ℕ) : ℝ := (2 ^ (j.log2 + 1) : ℝ)⁻¹

/-- The positive gain supplied by the single-ended schedule at list size `j - 1`. -/
noncomputable def listGain (j : ℕ) : ℝ :=
  let m := middleFraction j
  let t := 1/2 - m
  m / ((j : ℝ) - 1) * (((1 - 1 / (j : ℝ)) * t / (j : ℝ)^2) ^ j)

private theorem middle_bounds {j : ℕ} (hj : 3 ≤ j) :
    (1 / (2 * (j : ℝ))) ≤ middleFraction j ∧ middleFraction j < 1 / (j : ℝ) := by
  have hp := Nat.log2_self_le (by omega : j ≠ 0)
  have hlt := (Nat.log2_lt (by omega : j ≠ 0)).mp (Nat.lt_succ_self j.log2)
  have hpow : (2 : ℝ) ^ (j.log2 + 1) ≤ 2 * j := by
    rw [pow_succ]
    have h : (2 : ℝ) ^ j.log2 ≤ (j : ℝ) := by exact_mod_cast hp
    linarith
  have hjpos : 0 < (j : ℝ) := by positivity
  have hlt' : (j : ℝ) < (2 : ℝ) ^ (j.log2 + 1) := by exact_mod_cast hlt
  unfold middleFraction
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le (by positivity) hpow, one_div_lt_one_div_of_lt hjpos hlt'⟩

/-- The parameters used in Theorem 3 satisfy the side constraints and the strict
master inequality of Theorem 1, uniformly over all integers `j ≥ 3`. -/
theorem listParameters {j : ℕ} (hj : 3 ≤ j) :
    let J : ℝ := j
    let m := middleFraction j
    let t := 1/2 - m
    let D := t / (J^2 * (J - 1))
    let r := listGain j
    let c := 1/J - (J - 1) * D / t
    let k := ((J - 1) * D / t) / c
    m ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < D ∧ 0 < t ∧ 0 < r ∧
      t + m * D ≤ (1 - m) / 2 ∧ 0 < c ∧
      0 < k ∧ k ≤ 1 ∧ D ≤ k * (1 - D) ∧
      (m*k) ^ (1 - 1/J) * r ^ (1/J) <
        m*D - (2*m + 2 + 1/c) * r := by
  dsimp only
  let J : ℝ := j
  let m := middleFraction j
  let t := 1/2 - m
  let D := t / (J^2 * (J - 1))
  let z := (1 - 1/J) * t / J^2
  let A := m / (J - 1)
  let r := listGain j
  have hJ : 3 ≤ J := by dsimp [J]; exact_mod_cast hj
  have hJp : 0 < J := by linarith
  have hJ₁ : 0 < J - 1 := by linarith
  have hm : 0 < m := lt_of_lt_of_le (by positivity) (middle_bounds hj).1
  have hm₃ : m < 1/3 :=
    (middle_bounds hj).2.trans_le (one_div_le_one_div_of_le (by norm_num) hJ)
  have ht : 0 < t := by dsimp [t]; linarith
  have ht₁ : t < 1/2 := by dsimp [t]; linarith
  have hD : 0 < D := by positivity
  have hDj : D < 1/J := by
    dsimp [D]
    rw [div_lt_div_iff₀ (by positivity) hJp]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ J - 1 by linarith)
      (sq_nonneg J)]
  have hz : 0 < z := div_pos (mul_pos (sub_pos.mpr (by
    rw [div_lt_one hJp]; linarith)) ht) (sq_pos_of_pos hJp)
  have hA : 0 < A := by positivity
  have hr : r = A * z^j := rfl
  have hlambda : (J - 1) * D / t = 1 / J^2 := by dsimp [D]; field_simp
  have hc : 1/J - 1/J^2 = (J - 1) / J^2 := by field_simp
  have hk : (1 / J^2) / ((J - 1) / J^2) = 1 / (J - 1) := by field_simp
  change m ∈ Set.Ioo 0 1 ∧ 0 < D ∧ 0 < t ∧ 0 < r ∧
      t + m * D ≤ (1 - m) / 2 ∧ 0 < 1/J - (J - 1) * D / t ∧
      0 < ((J - 1) * D / t) / (1/J - (J - 1) * D / t) ∧ _
  rw [hlambda, hc, hk]
  refine ⟨⟨hm, by linarith⟩, hD, ht, (by rw [hr]; positivity),
    ?_, by positivity, by positivity, (div_le_one hJ₁).mpr (by linarith), ?_, ?_⟩
  · dsimp [t]
    nlinarith [mul_lt_mul_of_pos_left (hDj.trans_le
      (one_div_le_one_div_of_le (by norm_num) (show 2 ≤ J by linarith))) hm]
  · change D ≤ 1/(J - 1) * (1 - D)
    rw [show 1/(J - 1) * (1 - D) = (1 - D)/(J - 1) by ring, le_div_iff₀ hJ₁]
    nlinarith [(lt_div_iff₀ hJp).mp hDj]
  · have hAz : A * z = (1 - 1/J) * (m*D) := by
      dsimp [A, z, D]
      field_simp
    have hmaster_rhs :
        (m * (1 / (J - 1))) ^ (1 - 1/J) * r ^ (1/J) =
          (1-1/J) * (m*D) := by
      rw [show m * (1/(J-1)) = A by dsimp [A]; ring, hr, Real.mul_rpow hA.le
        (pow_nonneg hz.le _), ← Real.rpow_natCast_mul hz.le]
      change A ^ (1 - 1/J) * (A ^ (1/J) * z ^ (J * (1/J))) = _
      rw [show J * (1/J) = 1 by field_simp, Real.rpow_one, ← mul_assoc,
        ← Real.rpow_add hA, sub_add_cancel, Real.rpow_one, hAz]
    rw [hmaster_rhs]
    let b : ℝ := 1 / (2 * J^2)
    have hb : 0 < b := by positivity
    have hz_b : z ≤ b := by
      dsimp [z, b]
      rw [show 1 / (2 * J^2) = (1/2) / J^2 by ring]
      apply div_le_div_of_nonneg_right _ (sq_nonneg J)
      exact (mul_le_of_le_one_left ht.le (by linarith [one_div_pos.mpr hJp])).trans ht₁.le
    have hb₁ : b ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hr_bound : r ≤ m * D * b^2 := by
      have he : j = (j - 1) + 1 := by omega
      have hpow : z^(j - 1) ≤ b^2 :=
        (pow_le_pow_left₀ hz.le hz_b _).trans (pow_le_pow_of_le_one hb.le hb₁ (by omega))
      have he' : z^j = z^(j - 1) * z := by conv_lhs => rw [he, pow_succ]
      rw [hr, he', show A * (z^(j - 1) * z) = (A*z) * z^(j - 1) by ring, hAz]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (mul_nonneg hm.le hD.le)
        (by linarith [one_div_pos.mpr hJp])) (pow_nonneg hz.le _)).trans
          (mul_le_mul_of_nonneg_left hpow (mul_nonneg hm.le hD.le))
    have hcoeff : 2*m + 2 + 1/((J-1)/J^2) ≤ 3*J := by
      rw [show 1 / ((J-1)/J^2) = J + 1 + 1/(J-1) by field_simp; ring]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (show 2 ≤ J - 1 by linarith)]
    have hscale : 3*J*b^2 < 1/J := by
      dsimp [b]
      rw [div_pow, one_pow, ← mul_div_assoc,
        div_lt_div_iff₀ (by positivity : 0 < (2 * J^2)^2) hJp]
      norm_num
      nlinarith [mul_nonneg (show 0 ≤ J^2-9 by nlinarith) (sq_nonneg J)]
    have hstrict : (2*m + 2 + 1/((J-1)/J^2))*r < m*D / J := calc
      _ ≤ (3*J)*r := mul_le_mul_of_nonneg_right hcoeff ((by rw [hr]; positivity))
      _ ≤ (3*J)*(m*D*b^2) := mul_le_mul_of_nonneg_left hr_bound (by positivity)
      _ = (m*D)*(3*J*b^2) := by ring
      _ < (m*D)*(1/J) := mul_lt_mul_of_pos_left hscale (mul_pos hm hD)
      _ = _ := by ring
    linarith [show (1 - 1/J)*(m*D) = m*D - m*D/J by ring]

set_option maxHeartbeats 500000 in
/-- The exact margin limit in Theorem 3(3), for the displayed sequence
`γ_j = listGain j / 2` for `j ≥ 3`. -/
theorem listMarginAsymptotic :
    Tendsto (fun j : ℕ => (j : ℝ)^2 * (listGain j / 2) ^ (1 / (j : ℝ))) atTop (𝓝 (1/2)) := by
  let prefactor (j : ℕ) : ℝ := middleFraction j / (2 * ((j : ℝ) - 1))
  have hone_div : Tendsto (fun j : ℕ => (1 : ℝ) / j) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmiddle : Tendsto middleFraction atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone_div ?_ ?_
    · exact Eventually.of_forall (fun j => by unfold middleFraction; positivity)
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with j hj
      exact (middle_bounds hj).2.le
  have hroot_lower :
      Tendsto (fun j : ℕ => (1 / ((j : ℝ)^3)) ^ (1 / (j : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv₀
      (by norm_num : (1 : ℝ) ≠ 0)
    have hpow := h.pow 3
    simp only [inv_one, one_pow] at hpow
    refine hpow.congr' (Eventually.of_forall (fun j => ?_))
    have hj : 0 ≤ (j : ℝ) := by positivity
    change (((j : ℝ) ^ (1 / (j : ℝ)))⁻¹)^3 =
      (1 / ((j : ℝ)^3)) ^ (1 / (j : ℝ))
    rw [one_div ((j : ℝ)^3), Real.inv_rpow (pow_nonneg hj _),
      ← Real.rpow_natCast_mul hj, mul_comm ((3 : ℕ) : ℝ), Real.rpow_mul_natCast hj, inv_pow]
  have hroot : Tendsto (fun j : ℕ => prefactor j ^ (1 / (j : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hroot_lower tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj
      have hj' : 4 ≤ (j : ℝ) := by exact_mod_cast hj
      have hp : 0 < (j : ℝ) := by linarith
      have hm := (middle_bounds (by omega : 3 ≤ j)).1
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      dsimp [prefactor]
      rw [le_div_iff₀ (by linarith : 0 < 2 * ((j : ℝ) - 1)), div_mul_eq_mul_div₀]
      refine le_trans ?_ hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ ((j : ℝ) - 4) by linarith) (sq_nonneg (j : ℝ))]
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj
      have hj' : 4 ≤ (j : ℝ) := by exact_mod_cast hj
      have hp : 0 < (j : ℝ) := by linarith
      have hm := (middle_bounds (by omega : 3 ≤ j)).2
      have hdenom : 0 < 2 * ((j : ℝ) - 1) := by linarith
      have hnonneg : 0 ≤ prefactor j :=
        div_nonneg (by unfold middleFraction; positivity) hdenom.le
      have hbound : prefactor j ≤ 1 := by
        dsimp [prefactor]
        rw [div_le_one hdenom]
        linarith [hm.trans_le (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hj')]
      calc
        _ ≤ (1 : ℝ) ^ (1 / (j : ℝ)) := Real.rpow_le_rpow hnonneg hbound (by positivity)
        _ = 1 := Real.one_rpow _
  have hscale : Tendsto (fun j : ℕ => prefactor j ^ (1 / (j : ℝ)) *
      (1 - 1 / (j : ℝ)) * (1/2 - middleFraction j)) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero, one_mul] using
      (hroot.mul (hone_div.const_sub 1)).mul (hmiddle.const_sub (1/2))
  refine hscale.congr' (by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with j hj
    let J : ℝ := j
    let z := (1 - 1/J) * (1/2 - middleFraction j) / J^2
    have hJ : 3 ≤ J := by dsimp [J]; exact_mod_cast hj
    have hJp : 0 < J := by linarith
    have hdenom : 0 < J - 1 := by linarith
    have hm : 0 ≤ middleFraction j := by unfold middleFraction; positivity
    have hhalf : 0 ≤ 1/2 - middleFraction j := by
      linarith [(middle_bounds hj).2.trans_le (one_div_le_one_div_of_le (by norm_num) hJ)]
    have hz : 0 ≤ z :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hJp).mpr (by linarith))) hhalf)
        (sq_nonneg J)
    have hfactor : listGain j / 2 = prefactor j * z^j := by
      change middleFraction j / (J - 1) * z^j / 2 =
        middleFraction j / (2 * (J - 1)) * z^j
      field_simp [hdenom.ne'] <;> ring
    have hpre : 0 ≤ prefactor j := div_nonneg hm (mul_nonneg (by norm_num) hdenom.le)
    have hzid : J^2 * z = (1 - 1/J) * (1/2 - middleFraction j) :=
      mul_div_cancel₀ _ (pow_ne_zero _ hJp.ne')
    change prefactor j ^ (1/J) * (1 - 1/J) * (1/2 - middleFraction j) =
      J^2 * (listGain j / 2)^ (1/J)
    rw [hfactor, Real.mul_rpow hpre (pow_nonneg hz _), ← Real.rpow_natCast_mul hz,
      show (j : ℝ) * (1/J) = 1 by change J * (1/J) = 1; field_simp, Real.rpow_one]
    calc
      _ = prefactor j ^ (1/J) * ((1 - 1/J) * (1/2 - middleFraction j)) := by rw [mul_assoc]
      _ = _ := by rw [← hzid]; ring)

/-- The maximum budget of the single-ended clock, including its per-length
consequence on balanced words. -/
theorem singleEndedCeiling {m D t : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (_hD : 0 < D) (ht : 0 < t) (hbudget : t + m*D ≤ (1 - m)/2)
    (hc : 0 < 1/2 - D/(2*t)) :
    m*D < (3 - 2*Real.sqrt 2)/2 ∧ (3 - 2*Real.sqrt 2)/2 < 0.08579 ∧
      ∀ n : ℝ, 0 < n → ∀ gain : ℝ, gain ≤ m*D*(n/2)/2 →
        gain < ((3 - 2*Real.sqrt 2)/8)*n ∧
        ((3 - 2*Real.sqrt 2)/8)*n < 0.02145*n ∧
        gain < ((3/2 - Real.sqrt 2)*n)/4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsqrt : (1.41421 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hDt : D < t := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*t)).mp (by linarith : D/(2*t) < 1/2)
    linarith
  have hbound : m*D < m*(1-m)/(2*(1+m)) := by
    rw [lt_div_iff₀ (by linarith [hm.1] : 0 < 2*(1+m))]
    have h : (1+m)*D < (1-m)/2 := by linarith
    nlinarith [mul_lt_mul_of_pos_left h hm.1]
  have hopt : m*(1-m)/(2*(1+m)) ≤ (3-2*Real.sqrt 2)/2 := by
    rw [div_le_iff₀ (by linarith [hm.1] : 0 < 2*(1+m))]
    nlinarith [sq_nonneg (1+m-Real.sqrt 2)]
  have h := hbound.trans_le hopt
  refine ⟨h, by linarith, fun n hn gain hg => ?_⟩
  have hgn : gain < ((3 - 2*Real.sqrt 2)/8)*n := by
    nlinarith [mul_lt_mul_of_pos_right h hn]
  exact ⟨hgn, mul_lt_mul_of_pos_right (by linarith) hn,
    hgn.trans_eq (by ring)⟩

/-- Proposition 5 on balanced inputs. The sums of the two words' savings
are controlled block by block. The usable gain is their smaller total. -/
theorem singleEndedBlockCeiling {ι : Type*} [Fintype ι] {m D t n : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hD : 0 < D) (ht : 0 < t)
    (hbudget : t + m*D ≤ (1 - m)/2) (hc : 0 < 1/2 - D/(2*t))
    (hn : 0 < n) (width left right : ι → ℝ)
    (hwidth : ∑ i, width i ≤ n/2)
    (hblock : ∀ i, left i + right i ≤ m*D*width i) :
    let gain := min (∑ i, left i) (∑ i, right i)
    gain ≤ m*D*(n/2)/2 ∧
    m*D*(n/2)/2 < ((3 - 2*Real.sqrt 2)/8)*n ∧
    ((3 - 2*Real.sqrt 2)/8)*n < 0.02145*n ∧
    gain < ((3/2 - Real.sqrt 2)*n)/4 := by
  intro gain
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hblock i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  have hpair := htotal.trans (mul_le_mul_of_nonneg_left hwidth (mul_pos hm.1 hD).le)
  have hg : gain ≤ m*D*(n/2)/2 := by
    unfold gain
    linarith [min_le_left (∑ i, left i) (∑ i, right i),
      min_le_right (∑ i, left i) (∑ i, right i)]
  obtain ⟨h1,h2,h3⟩ := (singleEndedCeiling hm hD ht hbudget hc).2.2 n hn _ le_rfl
  exact ⟨hg,h1,h2,hg.trans_lt h3⟩

/-- The exact margins used for the unique and fixed-list deletion thresholds. -/
noncomputable def deletionMargin (j : ℕ) : ℝ :=
  if j = 2 then pairGain / 2 else listGain j / 2

theorem deletionMargin_pos {j : ℕ} (hj : 2 ≤ j) : 0 < deletionMargin j := by
  by_cases he : j = 2
  · simp only [deletionMargin, ite_eq_left he]
    exact (by norm_num : (0 : ℝ) < 0.01139).trans pairCutoffBounds.2.2.1
  · simp only [deletionMargin, ite_eq_right he]
    exact half_pos ((listParameters (by omega : 3 ≤ j)).2.2.2.1)

/-- Logarithmic asymptotic used to invert the list-size margin in Theorem 3(3). -/
theorem logDeletionMarginAsymptotic :
    Tendsto (fun j : ℕ => Real.log (1 / deletionMargin j) /
      ((j : ℝ) * Real.log j)) atTop (𝓝 2) := by
  let F (j : ℕ) : ℝ := (j : ℝ)^2 * deletionMargin j ^ (1 / (j : ℝ))
  have hF : Tendsto F atTop (𝓝 (1 / 2)) := by
    refine listMarginAsymptotic.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with j hj
    simp [F, deletionMargin, show j ≠ 2 by omega]
  have hlog : Tendsto (fun j => Real.log (F j)) atTop (𝓝 (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hF
  have hjlog : Tendsto (fun j : ℕ => Real.log (j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrat : Tendsto (fun j => Real.log (F j) / Real.log j) atTop (𝓝 0) :=
    hlog.div_atTop hjlog
  have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub hrat
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with j hj
  have hj1 : 1 < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hjne : (j : ℝ) ≠ 0 := (zero_lt_one.trans hj1).ne'
  have hlogne : Real.log (j : ℝ) ≠ 0 := (Real.log_pos hj1).ne'
  have hγ : 0 < deletionMargin j := deletionMargin_pos (by omega)
  have hγ' : 0 < deletionMargin j ^ (1 / (j : ℝ)) := Real.rpow_pos_of_pos hγ _
  dsimp [F]
  rw [Real.log_mul (pow_ne_zero _ hjne) hγ'.ne', Real.log_pow, Real.log_rpow hγ,
    one_div (deletionMargin j), Real.log_inv]
  field_simp
  ring

/-- Exact eventual form of the list-size lower bound in Theorem 3(3).
The premise is the margin inequality supplied by any positive-rate code. -/
theorem listSizeLowerBound_of_margin (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ j : ℕ, 2 ≤ j →
      deletionMargin j ≤ ε →
      κ * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤ (j - 1 : ℕ) := by
  let a := (2 + κ⁻¹) / 2
  have hk2 : 2 * κ < 1 := by linarith
  have ha : 2 < a := by
    dsimp [a]
    have h : 2 < κ⁻¹ := by
      rw [← one_div, lt_div_iff₀ hκ]
      exact hk2
    linarith
  have hka : κ * a < 1 := by
    dsimp [a]
    have h := mul_inv_cancel₀ hκ.ne'
    nlinarith only [h, hk2]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (logDeletionMarginAsymptotic.eventually (gt_mem_nhds ha))
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - κ * a))
  let J := max 3 (max N K)
  have hJ : 3 ≤ J := le_max_left _ _
  let candidates := Finset.Ico 2 J
  have hc : candidates.Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ := candidates.exists_min_image deletionMargin hc
  have hj₀₂ := (Finset.mem_Ico.mp hj₀).1
  refine ⟨min (Real.exp (-Real.exp 1)) (deletionMargin j₀),
    lt_min (Real.exp_pos _) (deletionMargin_pos hj₀₂), ?_⟩
  intro ε hε j hj hmargin
  have hjJ : J ≤ j := by
    by_contra! hh
    exact not_lt_of_ge
      ((hmin j (Finset.mem_Ico.mpr ⟨hj, hh⟩)).trans hmargin)
      (hε.2.trans_le (min_le_right _ _))
  have hjN : N ≤ j := (le_max_left N K).trans ((le_max_right 3 _).trans hjJ)
  have hjK : K ≤ j := (le_max_right N K).trans ((le_max_right 3 _).trans hjJ)
  let X := Real.log (1 / ε)
  have hX : Real.exp 1 < X := by
    have h := Real.log_lt_log hε.1 (hε.2.trans_le (min_le_left _ _))
    rw [Real.log_exp] at h
    dsimp [X]
    rw [one_div, Real.log_inv]
    linarith
  have hXp : 0 < X := (Real.exp_pos _).trans hX
  have hlogX : 1 < Real.log X := (Real.lt_log_iff_exp_lt hXp).mpr hX
  have hj1 : 1 < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hjlog : 0 < Real.log (j : ℝ) := Real.log_pos hj1
  have hjp : 0 < (j : ℝ) := zero_lt_one.trans hj1
  have hγ : 0 < deletionMargin j := deletionMargin_pos hj
  have hXj : X ≤ a * (j : ℝ) * Real.log j := by
    have hm := Real.log_le_log hγ hmargin
    have hrat : Real.log (1 / deletionMargin j) / ((j : ℝ) * Real.log j) < a := hN j hjN
    have hf := (div_lt_iff₀ (mul_pos hjp hjlog)).mp hrat
    simp only [one_div, Real.log_inv] at hf
    simp only [X, one_div, Real.log_inv]
    linarith only [hm, hf]
  have hjcomp : κ * a * (j : ℝ) ≤ (j : ℝ) - 1 := by
    have hpos : 0 < 1 - κ*a := sub_pos.mpr hka
    have hjgt : 1 / (1 - κ*a) < (j : ℝ) := hK.trans_le (Nat.cast_le.mpr hjK)
    have hm := (div_lt_iff₀ hpos).mp hjgt
    nlinarith only [hm]
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one,
    div_le_iff₀ (show 0 < Real.log X by linarith)]
  by_cases hjx : X ≤ (j : ℝ)
  · have h₁ := mul_le_mul_of_nonneg_left hjx hκ.le
    have h₂ : κ * (j : ℝ) ≤ κ * a * j := by
      nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) (mul_nonneg hκ.le hjp.le)]
    have h₃ := mul_le_mul_of_nonneg_left hlogX.le (sub_nonneg.mpr hj1.le)
    calc
      _ ≤ κ * j := h₁
      _ ≤ (j : ℝ) - 1 := h₂.trans hjcomp
      _ ≤ _ := by simpa using h₃
  · have hlogs := Real.log_le_log hjp (le_of_lt (lt_of_not_ge hjx))
    have haj : 0 ≤ a * (j : ℝ) := mul_nonneg (by linarith) hjp.le
    have hXupper := hXj.trans (mul_le_mul_of_nonneg_left hlogs haj)
    calc
      _ ≤ κ * (a * (j : ℝ) * Real.log X) := mul_le_mul_of_nonneg_left hXupper hκ.le
      _ = (κ * a * (j : ℝ)) * Real.log X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hjcomp (by linarith)

/-- The list-size consequence of Theorem 3's zero-rate premise, stated with
each fixed coefficient below one half. -/
theorem positiveBinaryRate_listSizeLowerBound
    (hzero : ∀ L : ℕ, 1 ≤ L → ∀ δ ∈ Set.Ioc (1 / 2 - deletionMargin (L + 1)) 1,
      deletionListRate Bool L δ = 0)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ L : ℕ, 1 ≤ L →
      0 < deletionListRate Bool L (1 / 2 - ε) →
      κ * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤ (L : ℝ) := by
  obtain ⟨ε₀, hε₀, hlower⟩ := listSizeLowerBound_of_margin κ hκ hκ'
  refine ⟨ε₀, hε₀, fun ε hε L hL hr => ?_⟩
  have hmargin : deletionMargin (L + 1) ≤ ε := by
    by_contra! h
    have hz := hzero L hL (1 / 2 - ε) ⟨by linarith, by linarith [hε.1]⟩
    rw [hz] at hr
    exact (lt_irrefl 0) hr
  have h := hlower ε hε (L + 1) (by omega) hmargin
  simpa using h

/-- Theorem 1 at the explicit gains used for every binary list size at least two. -/
def FixedListCommonSubsequenceBound : Prop :=
  ∀ j : ℕ, 3≤j → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ C : Finset (List Bool), (∀ w∈C,w.length=n) →
      2^(log2 (n : ℝ)^A) < (C.card : ℝ) →
        ∃ S : Finset (List Bool), S⊆C ∧ j≤S.card ∧ ∃ z : List Bool,
          (1/2+deletionMargin j)*(n : ℝ)≤(z.length : ℝ) ∧ ∀ w∈S,z.Sublist w

/-- The side and master inequalities ensure that the closed binary deletion
cutoff is positive. -/
theorem listGain_lt_one {j : ℕ} (hj : 3≤j) : listGain j < 1 := by
  let J : ℝ := j
  let m := middleFraction j
  let t := 1/2-m
  let D := t/(J^2*(J-1))
  let c := 1/J-(J-1)*D/t
  let k := ((J-1)*D/t)/c
  let r := listGain j
  have h := listParameters hj
  change m ∈ Set.Ioo (0 : ℝ) 1 ∧ 0<D ∧ 0<t ∧ 0<r ∧
      t+m*D≤(1-m)/2 ∧ 0<c ∧ 0<k ∧ k≤1 ∧ D≤k*(1-D) ∧
      (m*k)^(1-1/J)*r^(1/J) < m*D-(2*m+2+1/c)*r at h
  obtain ⟨hm,hD,ht,hr,hside,hc,hk,hk₁,hDk,hmaster⟩ := h
  have hnonneg : 0≤(m*k)^(1-1/J)*r^(1/J) :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hm.1.le hk.le) _) (Real.rpow_nonneg hr.le _)
  have hc₀ : 0≤1/c := by positivity
  have hcoef : 1≤2*m+2+1/c := by linarith [hm.1]
  have hrS := mul_le_mul_of_nonneg_right hcoef hr.le
  have hSB : m*D<1/2 := by linarith [hm.1]
  change r<1
  linarith

/-- The full fixed-list-size operational implication in Theorem 3(1),
including uniform blocklength and the exact closed endpoint. -/
theorem binaryFixedList_operationalConsequence (hMulti : FixedListCommonSubsequenceBound)
    (L : ℕ) (hL : 2≤L) :
    let θ := 1/2-deletionMargin (L+1)
    (∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Set.Icc θ 1,
      (maxDeletionListSize Bool n ⌊δ*(n : ℝ)⌋₊ L : ℝ)≤2^(log2 (n : ℝ)^A)) ∧
    (∀ δ ∈ Set.Icc θ 1, deletionListRate Bool L δ=0) ∧
    deletionListThreshold Bool L≤θ ∧ θ<1/2 := by
  let θ := 1/2-deletionMargin (L+1)
  have hj : 3≤L+1 := by omega
  have hθp : 0<θ := by
    dsimp only [θ,deletionMargin]
    rw [ite_eq_right (by omega)]
    linarith [listGain_lt_one hj]
  have hθlt : θ<1/2 := by
    dsimp only [θ]
    linarith [deletionMargin_pos (j:=L+1) (by omega)]
  obtain ⟨A,hA⟩ := hMulti (L+1) hj
  have hB : ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Set.Icc θ 1,
      (maxDeletionListSize Bool n ⌊δ*(n : ℝ)⌋₊ L : ℝ)≤2^(log2 (n : ℝ)^A) := by
    filter_upwards [hA] with n hn δ hδ
    refine maxDeletionListSize_le_of_commonSubsequence Bool hδ.2 ?_
    intro C hC hCt
    obtain ⟨S,hS,hSc,z,hz,hs⟩ := hn C hC hCt
    have hcoef : 1-δ≤1/2+deletionMargin (L+1) := by
      have hh := hδ.1
      dsimp only [θ] at hh
      linarith
    exact ⟨S,hS,by omega,z,(mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)).trans hz,hs⟩
  have hzero (δ : ℝ) (hδ : δ∈Set.Icc θ 1) : deletionListRate Bool L δ=0 :=
    (zeroDeletionListRate_of_quasipolynomial Bool (by omega) δ A
      (hB.mono fun n hn => hn δ hδ)).1
  exact ⟨⟨A,hB⟩,hzero,deletionListThreshold_le_of_zero_above Bool hθp.le
    (fun δ hδ => hzero δ ⟨hδ.1.le,hδ.2⟩),hθlt⟩

/-- The paper's all-list-size zero-rate implication, with the two-ended
branch already proved and the fixed-list-size LCS as an explicit premise. -/
theorem binaryList_operationalZeroRate (hMulti : FixedListCommonSubsequenceBound)
    (L : ℕ) (hL : 1≤L) (δ : ℝ) (hδ : δ∈Set.Ioc (1/2-deletionMargin (L+1)) 1) :
    deletionListRate Bool L δ=0 := by
  rcases eq_or_lt_of_le hL with h | h
  · subst L
    have hf : 1/2-deletionMargin (1+1)=(1-pairGain)/2 := by
      norm_num [deletionMargin] <;> ring
    rw [hf] at hδ
    obtain ⟨A,hA,hzero⟩ := adversarial_deletion_binary_unique_threshold.1 δ hδ
    exact hzero
  · exact (binaryFixedList_operationalConsequence hMulti L h).2.1 δ ⟨hδ.1.le,hδ.2⟩

/-- The unconditional fixed-list common subsequence theorem. -/
theorem fixedListCommon : FixedListCommonSubsequenceBound := by
  intro j hj
  obtain ⟨hm,hD,ht,hr,hs,hc,hk,hk',hside,hmaster⟩ := listParameters hj
  have hne : j ≠ 2 := by omega
  have hdy : ∃ p q : ℕ, middleFraction j = (p:ℝ)/2^q :=
    ⟨1,j.log2+1,by simp [middleFraction,one_div]⟩
  obtain ⟨A,hA⟩ := Rotation.parametric (show 2 ≤ j by omega) hm.1 hm.2 hdy
    hD ht hr hs (by simp [Rotation.lossRate,hne]) hc hk hk'
    (by simp [Rotation.lossRate,hne]) hside hmaster
  refine ⟨A,?_⟩
  filter_upwards [hA] with n hn C hlen hsize
  obtain ⟨S,hS,hcard,y,hy,hsub⟩ := hn C hlen hsize
  refine ⟨S,hS,hcard,y,?_,hsub⟩
  rw [deletionMargin,ite_eq_right hne]
  linarith only [hy]

/-- Theorem 3(1), with a uniform threshold in δ for each L ≥ 2. -/
theorem binaryFixedList_bound (L : ℕ) (hL : 2 ≤ L) :
    let θ := 1/2-deletionMargin (L+1)
    (∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Set.Icc θ 1,
      (maxDeletionListSize Bool n ⌊δ*(n : ℝ)⌋₊ L : ℝ) ≤ 2^(log2 (n : ℝ)^A)) ∧
    (∀ δ ∈ Set.Icc θ 1, deletionListRate Bool L δ=0) ∧
    deletionListThreshold Bool L ≤ θ ∧ θ < 1/2 :=
  binaryFixedList_operationalConsequence fixedListCommon L hL

/-- Theorem 3(3), operational list size. -/
theorem binaryList_divergence (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ L : ℕ, 1 ≤ L →
      0 < deletionListRate Bool L (1 / 2 - ε) →
      κ * Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ≤ (L : ℝ) :=
  positiveBinaryRate_listSizeLowerBound (binaryList_operationalZeroRate fixedListCommon) κ hκ hκ'

/-- Corollary 1, including both endpoints and all list sizes. -/
theorem binaryList_shortening (L : ℕ) (hL : 1 ≤ L) (δ : ℝ)
    (hδ : δ ∈ Set.Icc 0 (1/2-deletionMargin (L+1))) :
    deletionListRate Bool L δ ≤ 1-δ/(1/2-deletionMargin (L+1)) := by
  rcases eq_or_lt_of_le hL with he | he
  · subst L
    have hθ : 1/2-deletionMargin (1+1) = (1-pairGain)/2 := by
      norm_num [deletionMargin] <;> ring
    rw [hθ] at hδ ⊢
    exact adversarial_deletion_binary_unique_shortening hδ
  have hp : 0 < 1/2-deletionMargin (L+1) := by
    rw [deletionMargin,ite_eq_right (by omega)]
    linarith [listGain_lt_one (show 3 ≤ L+1 by omega)]
  obtain ⟨⟨A,hA⟩,_,_,hθ⟩ := binaryFixedList_bound L he
  have h := deletionListRate_le_threshold_line Bool hL hp (by linarith) hδ.1 hδ.2
    (fun d hd => (zeroDeletionListRate_of_quasipolynomial Bool hL d A
      (hA.mono fun n hn => hn d ⟨hd.1.le,hd.2.le⟩)).2)
  have heq : log2 (Fintype.card Bool : ℝ) = 1 := by
    simp only [Fintype.card_bool,Nat.cast_ofNat,log2]
    exact div_self (Real.log_pos (by norm_num)).ne'
  rwa [heq,mul_one] at h

noncomputable def alphabetCutoff (q L : ℕ) : ℝ :=
  1 - (1 + 2*deletionMargin (L+1))/q

theorem binary_margin_lt_half {L : ℕ} (hL : 1 ≤ L) : deletionMargin (L+1) < 1/2 := by
  rcases eq_or_lt_of_le hL with he | he
  · subst L
    norm_num [deletionMargin]
    linarith [pairScalarBounds.2.2.2.1]
  · rw [deletionMargin,ite_eq_right (by omega)]
    linarith [listGain_lt_one (show 3 ≤ L+1 by omega)]

theorem alphabetCutoff_bounds {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    alphabetCutoff q L ∈ Set.Ioo (0:ℝ) 1 := by
  have hp := deletionMargin_pos (j:=L+1) (by omega)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  unfold alphabetCutoff
  constructor
  · apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < (q:ℝ))]
    linarith [binary_margin_lt_half hL]
  · exact sub_lt_self _ (by positivity)

section Alphabet
variable (α : Type*) [Fintype α] [DecidableEq α] {L : ℕ} {δ : ℝ}

/-- Theorem 4, finite code-size bound for arbitrary alphabets. The
endpoint is included for list sizes at least two. -/
theorem alphabet_size (hq : 2 ≤ Fintype.card α) (hL : 1 ≤ L) (hd : δ ≤ 1)
    (hδ : alphabetCutoff (Fintype.card α) L < δ ∨
      (2 ≤ L ∧ alphabetCutoff (Fintype.card α) L ≤ δ)) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (maxDeletionListSize α n ⌊δ*n⌋₊ L:ℝ) ≤
      2^(log2 (n:ℝ)^A) := by
  let q := Fintype.card α
  let β := 1 - (1-δ)*q/2
  have hqp : 0 < (q:ℝ) := by unfold q; positivity
  have hβ : β ≤ 1 := sub_le_self _ (by have := sub_nonneg.mpr hd; positivity)
  have hh : alphabetCutoff q L ≤ δ := hδ.elim (fun h => h.le) And.right
  unfold alphabetCutoff at hh
  have hlow : 1/2-deletionMargin (L+1) ≤ β := by
    have hl := (le_div_iff₀ hqp).mp
      (show 1-δ ≤ (1+2*deletionMargin (L+1))/q by linarith)
    unfold β
    linarith
  have hb : β ∈ Set.Icc (0:ℝ) 1 := ⟨(sub_pos.mpr (binary_margin_lt_half hL)).le.trans hlow,hβ⟩
  have hkeep : (1-δ)*q ≤ 2*(1-β) := by unfold β; linarith
  rcases eq_or_lt_of_le hL with he | he
  · subst L
    have hstrict : alphabetCutoff q 1 < δ := hδ.resolve_right (by omega)
    unfold alphabetCutoff at hstrict
    have hl := (lt_div_iff₀ hqp).mp
      (show 1-δ < (1+2*deletionMargin (1+1))/q by linarith)
    norm_num [deletionMargin] at hl
    have hβ' : (1-pairGain)/2 < β := by unfold β; linarith
    obtain ⟨A,hA,_⟩ := adversarial_deletion_binary_unique_threshold.1 β ⟨hβ',hβ⟩
    exact Rotation.projection_bound α hq hL hb hd hkeep hA
  · obtain ⟨A,hA⟩ := (binaryFixedList_bound L he).1
    exact Rotation.projection_bound α hq hL hb hd hkeep (A:=A)
      (hA.mono fun n hn => hn β ⟨hlow,hβ⟩)

theorem alphabet_zero (hq : 2 ≤ Fintype.card α) (hL : 1 ≤ L)
    (hδ : δ ∈ Set.Ioc (alphabetCutoff (Fintype.card α) L) 1) :
    deletionListRate α L δ = 0 := by
  let _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,hA⟩ := alphabet_size α hq hL hδ.2 (Or.inl hδ.1)
  exact (zeroDeletionListRate_of_quasipolynomial α hL δ A hA).1

/-- The endpoint convention in the paper. Rate at one is zero, and
including zero cannot change the supremum of a subset of (0,1). -/
theorem deletionListThreshold_eq_open (hq : 2 ≤ Fintype.card α) (hL : 1 ≤ L) :
    deletionListThreshold α L = sSup {δ ∈ Set.Ioo (0 : ℝ) 1 | 0 < deletionListRate α L δ} := by
  let S := {δ ∈ Set.Ioo (0 : ℝ) 1 | 0 < deletionListRate α L δ}
  let T := {δ ∈ Set.Icc (0 : ℝ) 1 | 0 < deletionListRate α L δ}
  have h1 : deletionListRate α L 1 = 0 :=
    alphabet_zero α hq hL ⟨(alphabetCutoff_bounds hq hL).2, le_rfl⟩
  have hs : BddAbove S := ⟨1,fun _ hx => hx.1.2.le⟩
  have ht : BddAbove T := ⟨1,fun _ hx => hx.1.2⟩
  have hsub : S ⊆ T := fun _ hx => ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2⟩
  have hzero : 0 ≤ sSup S := by
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      exact hx.1.1.le.trans (le_csSup hs hx)
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
  change sSup T = sSup S
  by_cases h : T.Nonempty
  · refine le_antisymm (csSup_le h ?_) ?_
    · intro x hx
      rcases hx.1.1.eq_or_lt with hz | hz
      · exact hz ▸ hzero
      have hx1 : x < 1 := hx.1.2.lt_of_ne fun e => by
        have he := hx.2
        rw [e,h1] at he
        exact lt_irrefl _ he
      exact le_csSup hs (show x ∈ S from ⟨⟨hz,hx1⟩,hx.2⟩)
    · by_cases h' : S.Nonempty
      · exact csSup_le_csSup ht h' hsub
      · obtain ⟨x,hx⟩ := h
        rw [Set.not_nonempty_iff_eq_empty.mp h', Real.sSup_empty]
        exact hx.1.1.trans (le_csSup ht hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp h,
        Set.not_nonempty_iff_eq_empty.mp (fun hs => h (hs.mono hsub))]

theorem alphabet_unique (hq : 2 ≤ Fintype.card α) :
    deletionListThreshold α 1 ≤ 1 - (191-4*Real.sqrt 5)/(178*Fintype.card α) := by
  have h := deletionListThreshold_le_of_zero_above α
    (alphabetCutoff_bounds hq (le_refl 1)).1.le (fun _ hd => alphabet_zero α hq le_rfl hd)
  refine h.trans_eq ?_
  norm_num [alphabetCutoff,deletionMargin,pairGain_exact.2]
  ring

theorem alphabet_shortening (hq : 2 ≤ Fintype.card α) (hL : 1 ≤ L)
    (hδ : δ ∈ Set.Icc 0 (alphabetCutoff (Fintype.card α) L)) :
    deletionListRate α L δ ≤ (1-δ/alphabetCutoff (Fintype.card α) L)*log2 (Fintype.card α) := by
  let _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hp,hl⟩ := alphabetCutoff_bounds hq hL
  refine deletionListRate_le_threshold_line α hL hp hl hδ.1 hδ.2 ?_
  intro d hd
  obtain ⟨A,hA⟩ := alphabet_size α hq hL hd.2.le (Or.inl hd.1)
  exact (zeroDeletionListRate_of_quasipolynomial α hL d A hA).2

theorem alphabet_divergence (hq : 2 ≤ Fintype.card α) (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1/2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, ∀ L : ℕ, 1 ≤ L →
      0 < deletionListRate α L (1 - 1/(Fintype.card α:ℝ) - ε) →
      κ * Real.log (1/ε) / Real.log (Real.log (1/ε)) ≤ (L:ℝ) := by
  let q : ℝ := Fintype.card α
  have hq' : 2 ≤ q := by unfold q; exact_mod_cast hq
  have hp : 0 < q := by linarith
  let C := q/2
  have hc : 1 ≤ C := by unfold C; linarith
  have hc' : 0 < C := by linarith
  obtain ⟨b,hkb,hb'⟩ := exists_between hk'
  have hb := hk.trans hkb
  obtain ⟨u,hu,hu'⟩ := listSizeLowerBound_of_margin b hb hb'
  obtain ⟨v,hv,hv'⟩ := Rotation.rescale_log_ratio hc hk hkb
  refine ⟨min v (u/C),lt_min hv (div_pos hu hc'),?_⟩
  intro ε hε L hL hrate
  have hpos := hε.1
  have h1 := hε.2.trans_le (min_le_left _ _)
  have h2 := (lt_div_iff₀ hc').mp (hε.2.trans_le (min_le_right _ _))
  have hmargin : deletionMargin (L+1) ≤ C*ε := by
    by_contra! hh
    have hδ : alphabetCutoff (Fintype.card α) L < 1-1/q-ε := by
      change 1-(1+2*deletionMargin (L+1))/q < _
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [sub_mul,div_mul_cancel₀ _ hp.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
      unfold C at hh
      linarith
    have hd : 1-1/q-ε ≤ 1 := by linarith [one_div_pos.mpr hp]
    exact (alphabet_zero α hq hL ⟨hδ,hd⟩).not_gt hrate
  refine (hv' ε ⟨hpos,h1⟩).trans ?_
  simpa using hu' (C*ε) ⟨by positivity,by rwa [mul_comm]⟩ (L+1) (by omega) hmargin

end Alphabet

run_cmd do
  for result in #[``binary_margin_lt_half, ``alphabetCutoff_bounds, ``alphabet_size, ``alphabet_zero, ``alphabet_unique, ``alphabet_shortening, ``alphabet_divergence,
      ``fixedListCommon, ``binaryFixedList_bound, ``binaryList_divergence, ``binaryList_shortening,
      ``mem_wordsOfLength, ``wordsOfLength_card, ``exists_maxDeletionListSize_code,
      ``card_le_maxDeletionListSize, ``maxDeletionListSize_le_alphabet_pow,
      ``one_le_maxDeletionListSize, ``maxDeletionListSize_le_prefix_factor,
      ``commonSubsequence_card_le_of_listDecodable, ``nat_sub_floor_le_of_common_length,
      ``maxDeletionListSize_le_of_commonSubsequence, ``deletionListBlockRate_le_alphabet,
      ``deletionListRate_le_prefix, ``deletionListRate_le_threshold_line,
      ``zeroDeletionListRate_of_quasipolynomial, ``commonSubsequence_zeroRate_consequence,
      ``deletionListThreshold_le_of_zero_above, ``binaryPair_operationalConsequence,
      ``deletionMargin_pos, ``logDeletionMarginAsymptotic, ``listSizeLowerBound_of_margin,
      ``positiveBinaryRate_listSizeLowerBound,
      ``pairDirectCell_subsequence, ``pairReservedWidth_eq, ``pairTraversal_length_add_shortfall, ``pairTwoEnded_commonSubsequence,
      ``pairReservation_meanShortfall, ``pairReservation_meanShortfall_le,
      ``mem_phaseWindowStarts, ``sum_phaseWindowStarts, ``pairSelectedWidth_spec,
      ``pairPhaseExcess_window_identity, ``pairPhaseAveragedExcess,
      ``pairDirect_phase_bound, ``pairDirect_phase_product_bound, ``pairDirect_mean_of_phase_diff,
      ``pairDirect_mean, ``pairNormalizedExcess_eq_of_signature,
      ``pairMarkWeight_nonneg, ``pairMarkWeight_sum_one, ``pairMarkWeight_expectation,
      ``pairMarksMean_eq_sum_marks, ``pairMarksMean_width, ``pairMarksMean_excess,
      ``pairMarksMean_piece_bounds,
      ``pairPieceProduct_tail, ``pairMarkConcentration, ``phaseCells_zeroMass_le,
      ``pairPieceMarkWeight_nonneg, ``pairPieceMarkWeight_sum_one,
      ``pairPieceMarkedExcess_mean, ``pairPieceMarkedExcess_bounds, ``pairActualMarks_tail,
      ``phaseWindowStarts_eq_map, ``real_window_gain_of_nat,
      ``exists_pairLeader_consecutive_plan, ``pairPieceMark_positive_excess, ``exists_pairLeader_piece_plan,
      ``pairTraversal_skip_mean_lower, ``phaseError_le_markPhaseError,
      ``pairPiece_end_le, ``pairPieceWidth_sum, ``pairPieceWidth_le, ``pairGapPiece_length,
      ``pairGapPieces_flatten, ``exists_pairLeader_prefix_plan, ``pairSlice_window_eq,
      ``pairPieceMarkWeight_global, ``pairPieceMarkedExcess_global, ``exists_pairLeader_prefix_global_plan,
      ``windowZeroCount_reverse, ``slidingDeficit_reverse, ``slidingDeficit_full_reverse,
      ``pairProfile_reverse, ``pairLocalRegularity_reverse,
      ``pairTraversal_noCross_budget, ``pairTraversal_markedWidth_bounds, ``pairGood_expectation_lower,
      ``pairTwoEnded_averaging, ``pairTraversal_mean_algebra, ``pairTwoEnded_tail_constants,
      ``pairTwoEnded_skip_mean_bound, ``pairTwoEnded_good_skip_mean, ``pairTwoEnded_mark_averaging,
      ``pairTwoEnded_parameter_bounds,
      ``pairPieceProductWeight_nonneg, ``pairPieceProductWeight_sum_one, ``pairPieceProduct_sum_mean,
      ``pairPieceMarkedWidth_mean, ``pairPrefixMarkWeight_nonneg, ``pairPrefixMarkWeight_sum_one,
      ``pairPrefixMarkedExcess_mean, ``pairPrefixMarkedWidth_mean, ``pairPrefixMarkedExcess_bounds,
      ``pairPieceMarkedWidth_bounds, ``pairPrefixMarkedWidth_bounds,
      ``exists_pairTwoEnded_good_plan, ``pairPrefixMarkActualStats,
      ``pairTraversal_weighted_gain_mean, ``pairTraversal_weighted_gain_bounds,
      ``pairTwoEnded_actual_averaging, ``pairTwoEnded_block_of_stage, ``pairTwoEnded_block,
      ``pairDirect_wordMean_le_of_forall, ``pairDirect_mean_sum_product,
      ``pair_one_deficit_eq_empty, ``pairBlock_zeroWidth_mean,
      ``pairBlock_profile_lower, ``pairBlock_twoEnded_gain, ``pairBlock_grid,
      ``pairBlock_stage_setup, ``pairBlock_mean_one, ``pairBlock_mean_of_stage, ``pairBlock_mean,
      ``pairDistinct_of_regular_signature,
      ``dyadicLawMean_absCont, ``dyadic_entropy_drop_eq, ``dyadic_entropy_drop_ge_tv,
      ``regularity_labelEntropy_le, ``exists_depth_of_two_potential_budgets,
      ``exists_pair_regularity_depth, ``regularityParentMass_or_le,
      ``regularity_law_mass_le_entropy_drop, ``regularity_density_mass_le_sqrt_drop,
      ``regularity_exception_fraction_le, ``regularityFiniteLabel_tail,
      ``regularityIntervalLabelLaw_refine, ``regularityEventMass_diff_le_tv,
      ``regularityEventMass_dyadicMean_diff_le,
      ``regularityLabelAt_tail_eq, ``regularityIntervalLabelLaw_tail_eq,
      ``regularityWidth_split, ``regularityBlockStart_child, ``regularityDyadicLabelLaw_refine,
      ``regularity_sum_children, ``regularityConditionalLabelEntropy_drop,
      ``regularityGapCount_refine, ``regularityDyadicDensity_nonneg, ``regularityDyadicDensity_refine,
      ``regularityDyadicDensityPotential_drop, ``regularityConditionalLabelEntropy_antitone,
      ``regularityDyadicDensityPotential_antitone, ``regularityDyadicDensityPotential_le_one,
      ``regularityDyadicExceptionalMass_le, ``exists_actual_regularity_depth,
      ``regularityDepthBudget_fits, ``regularityCoordinate_last_le,
      ``regularityFirstChild_bounds, ``regularityChildRun_geometry, ``regularityGapCount_add,
      ``regularityGapCount_inner_le, ``regularity_zeroCount, ``regularity_inner_progression_width,
      ``regularity_progression_width, ``regularity_allWidth_deficit, ``regularityLocal_bounds,
      ``pair_allSubinterval_regularity,
      ``nestedResidual_counts, ``nestedTokenDemandCount, ``thresholdTokenDemandCount,
      ``nestedTokenDemandSandwich, ``thresholdTokenDemandSandwich,
      ``demandUnpairedAt_iff_label, ``mem_observedResidual_iff_label, ``removeCommonPrefix, ``slidingDeficit_eq_total, ``integerIntervalDeficitLipschitz,
      ``listMarginAsymptotic, ``listParameters, ``singleEndedCeiling, ``singleEndedBlockCeiling,
      ``deletionListThreshold_eq_open, ``pairGain_exact,
      ``pairAlpha_exact,
      ``pairScalarBounds, ``pairCutoffBounds, ``pairCost_at_gain,
      ``pairCost_deriv_at_gain, ``pairCost_concave, ``pairCost_tangent,
      ``unitGapWord_count_one, ``unitGapWord_count_zero, ``piecewise_pairLcsLength_le,
      ``exists_distinct_pair_of_large_mean, ``pairSignatureClass_mean_bound,
      ``pairDistinct_of_signatureClass_mean, ``pairDistinct_of_paper_stage_mean,
      ``densityPotentialDrop_nonneg, ``densityPotentialDrop_ge_of_spread,
      ``densityLossConstant_pos, ``dyadic_densityPotentialDrop_ge,
      ``slidingDeficit_subinterval_diff, ``slidingDeficit_progression_of_inner,
      ``pairDeficitNumerator_eq, ``pairDeficitNumerator_le, ``pairDeficitSignatureDigit_eq_iff,
      ``pairSignatureCode_card_le, ``pairSignatureDepthSlots_le, ``pairSignatureCode_eventually_le,
      ``pairSignatureCount_eventually, ``pairSignatureDepthSlots_mono,
      ``encodePairSignature_injOn, ``pairSignatureRecordsCount_eventually,
      ``exists_pairSignatureClass_eventually,
      ``pairOrientWord_length, ``pairOrientWord_involutive, ``pairOrientWord_sublist,
      ``pairCountBits, ``pairOrientWord_majority, ``pairParseUnits_expand,
      ``pairParseUnits_counts, ``pairPaddedGap_count, ``pairPadExtent_bounds,
      ``pairWord_gapBlocks_flatten, ``pairPaddedGap_slice, ``pairWordBlock_localEstimate,
      ``pairThresholdRationals_card, ``pairThresholdRationals_pos, ``pairThresholdReals_one,
      ``pairThresholdReals_eventual, ``pairThresholdReals_mem_iff, ``pairWordMajorityCount_bounds,
      ``pairWord_paddedGapCount_le, ``pairWord_exists_regular_depth, ``pairWordFullBlock_length,
      ``pairWordBlockGaps_length, ``pairWordBlockGaps_expand, ``pairSignatureWordDigit_eq,
      ``pairThresholdFrac, ``pairWordFullBlockCount_le, ``pairActualSignature_depthSlots,
      ``pairActualBlockRecord_common, ``pairWordLeadingZeros_le, ``pairWordFullBlock_sum_le,
      ``pairWordRemainder_sum_le, ``pairWordPaddedLogLength_le, ``pairActualSignature_common_header,
      ``pairActualSignature_common_block, ``pairWordBadWidth_le, ``pairWordBlockGaps_flatten,
      ``pairDistinct_of_actual_signatureClass, ``adversarial_deletion_twoEnded_witness, ``adversarial_deletion_twoEnded_pair,
      ``adversarial_deletion_pairCommonSubsequence, ``adversarial_deletion_binary_unique_threshold,
      ``adversarial_deletion_binary_unique_shortening, ``listGain_lt_one,
      ``binaryFixedList_operationalConsequence, ``binaryList_operationalZeroRate,
      ``multiDirect_collision_card, ``multiDirect_product_mean, ``multiDirect_weighted_power,
      ``multiDirect_mean_lt_of_injective, ``multiDirect_truncatedTotal_bound, ``multiDirect_cell_witness,
      ``multiDirect_signature_bound, ``multiDirect_phase_capacity, ``multiDirect_zeroScale_capacity,
      ``Rotation.scan_control, ``Rotation.scan_net, ``Rotation.scan_spread,
      ``Rotation.leader_min, ``Rotation.schedule_spread, ``Rotation.block_net,
      ``Rotation.schedule_totals, ``Rotation.schedule_bounds,
      ``Rotation.schedule_reservation,
      ``Rotation.schedule_geometry, ``Rotation.event_reservation, ``Rotation.event_order,
      ``Rotation.le_stop_iff, ``Rotation.schedule_valid, ``Rotation.clock_word,
      ``Rotation.virtual_clock,
      ``Rotation.credit_digits, ``Rotation.depth_slots, ``Rotation.signature_count,
      ``Rotation.recorded_permitted, ``Rotation.recorded_signature_count,
      ``Rotation.fine_mono, ``Rotation.fine_nonneg, ``Rotation.fine_interval,
      ``Rotation.fine_sliding, ``Rotation.discarded_charge, ``Rotation.phase_average,
      ``Rotation.phase_lower, ``Rotation.surviving_width, ``Rotation.zero_scale,
      ``Rotation.majority_runs, ``Rotation.piece_deficit_bound, ``Rotation.grid_deficit,
      ``Rotation.allPieces_deficit, ``Rotation.fine_accounting, ``Rotation.Survivor.account,
      ``Rotation.signature_schedule,
      ``Rotation.region_width, ``Rotation.region_mass, ``Rotation.region_credit,
      ``Rotation.layout, ``Rotation.direct_from_gaps,
      ``Rotation.middle_mass, ``Rotation.bases_last, ``Rotation.middle_exception,
      ``Rotation.middle_depth, ``Rotation.middle_round, ``Rotation.middle_event,
      ``Rotation.middle_progression, ``Rotation.middle_local, ``Rotation.middle_regularity,
      ``Rotation.iid_atoms, ``Rotation.pair_atoms, ``Rotation.shifts, ``Rotation.atom_sum,
      ``Rotation.deficit_total, ``Rotation.follower_sum, ``Rotation.event_loss_le,
      ``Rotation.event_average, ``Rotation.loss_average, ``Rotation.total_savings, ``Rotation.stopping_bound, ``Rotation.shifted_word,
      ``Rotation.scan_cutoff, ``Rotation.schedule_cutoff, ``Rotation.floor_rate, ``Rotation.net_identity,
      ``Rotation.length_gain, ``Rotation.finite_gain, ``Rotation.eventual_slack,
      ``Rotation.class_budget, ``Rotation.signature_class, ``Rotation.slots_small,
      ``Rotation.depth_small, ``Rotation.width_large, ``Rotation.dyadic_room, ``Rotation.fine_width,
      ``Rotation.class_word, ``Rotation.unorient, ``Rotation.from_compatible,
      ``Rotation.slices_flatten, ``Rotation.fields_sum, ``Rotation.slice_mass, ``Rotation.fields_grid, ``Rotation.fields_eq,
      ``Rotation.tiled_word, ``Rotation.tiled_counts, ``Rotation.wordPieces_expand, ``Rotation.suffixAt_length, ``Rotation.wordPieces_counts, ``Rotation.mass_partition,
      ``Rotation.choose_scale, ``Rotation.zone_record, ``Rotation.make_stamp, ``Rotation.blockZone_size,
      ``Rotation.blockZone_fits, ``Rotation.zones_size, ``Rotation.zones_value, ``Rotation.common_value,
      ``Rotation.cells_order, ``Rotation.cells_credit, ``Rotation.cells_excess,
      ``Rotation.assembled_fits, ``Rotation.assembled_realized, ``Rotation.assembled_survivor,
      ``Rotation.assemble_class, ``Rotation.readRows_encode, ``Rotation.compatible_of_prepared,
      ``Rotation.padded_suffix, ``Rotation.regular_suffix, ``Rotation.stamp_all, ``Rotation.prepared_words, ``Rotation.parametric,
      ``Rotation.pair_subword, ``Rotation.two_symbols, ``Rotation.projected_size, ``Rotation.alphabet_transfer,
      ``Rotation.projection_round, ``Rotation.projection_bound, ``Rotation.rescale_log_ratio] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
