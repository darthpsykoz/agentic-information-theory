import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianEnergy
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The actual finite signed scan with iid normal rows and a uniform spike. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

abbrev Row (p : ℕ) := EuclideanSpace ℝ (Fin p)

def spikeSupports (p k : ℕ) : Finset (Finset (Fin p)) := (univ : Finset (Fin p)).powersetCard k

abbrev SpikeIndex (p k : ℕ) := ↥(spikeSupports p k) × (Fin k → Bool)

private theorem support_card {p k : ℕ} (S : ↥(spikeSupports p k)) : S.val.card = k :=
  (mem_powersetCard.mp S.property).2

private def supportIndex {p k : ℕ} (S : ↥(spikeSupports p k)) : ↥S.val ≃ Fin k :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, support_card S])

/-- Uniformly enumerating these indices chooses a k-subset and independent
uniform signs on that subset. -/
def spikeVector {p k : ℕ} (s : SpikeIndex p k) : Row p :=
  WithLp.toLp 2 fun i => if hi : i ∈ s.1.val then
    (if s.2 (supportIndex s.1 ⟨i, hi⟩) then -1 else 1) / sqrt (k : ℝ) else 0

theorem spikeIndex_card (p k : ℕ) : Fintype.card (SpikeIndex p k) = 2^k*p.choose k := by
  simp [SpikeIndex, spikeSupports, card_powersetCard, mul_comm]

theorem spikeVector_norm {p k : ℕ} (hk : 1 ≤ k) (s : SpikeIndex p k) : ‖spikeVector s‖ = 1 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hk)
  have hsq : ‖spikeVector s‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hf (i : Fin p) : (spikeVector s i)^2 = if i ∈ s.1.val then (1 : ℝ)/k else 0 := by
      by_cases hi : i ∈ s.1.val
      · simp only [spikeVector, PiLp.toLp_apply, dif_pos hi, if_pos hi, div_pow, sq_sqrt hp.le]
        split <;> norm_num
      · simp [spikeVector, hi]
    simp_rw [hf]
    rw [Finset.sum_ite_mem]
    simp [support_card s.1, hp.ne']
  nlinarith only [hsq, norm_nonneg (spikeVector s)]

/-- The exact cardinality bound entering the null union bound. -/
theorem signedScan_card_bound {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    (Fintype.card (SpikeIndex p k) : ℝ) ≤ exp (k * log (2*exp 1*p/k)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hk)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast ((zero_lt_one.trans_le hk).trans_le hkp)
  have hc : (p.choose k : ℝ) ≤ (exp 1 / k * p)^k :=
    (single_le_sum (fun i _ => Nat.cast_nonneg (p.choose i)) (mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_choose_le_exp_pow hkp)
  rw [spikeIndex_card]
  push_cast
  rw [exp_nat_mul, exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2 : ℝ)^k)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- Unplanted law with independent Gaussian rows. -/
def noiseMatrix (n p : ℕ) : Measure (Fin n → Row p) :=
  Measure.pi (fun _ => stdGaussian (Row p))

instance (n p : ℕ) : IsProbabilityMeasure (noiseMatrix n p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => stdGaussian (Row p)))

/-- Conditional planted law by adding the independent random
amplitude in the direction of the given spike. -/
def plantedRow {p : ℕ} (lam : ℝ≥0) (v : Row p) : Measure (Row p) :=
  ((stdGaussian (Row p)).prod (gaussianReal 0 1)).map
    (fun z : Row p × ℝ => z.1 + (sqrt (lam : ℝ)*z.2) • v)

instance {p : ℕ} (lam : ℝ≥0) (v : Row p) : IsProbabilityMeasure (plantedRow lam v) :=
  inferInstanceAs (IsProbabilityMeasure (((stdGaussian (Row p)).prod (gaussianReal 0 1)).map
    (fun z : Row p × ℝ => z.1 + (sqrt (lam : ℝ)*z.2) • v)))

def plantedMatrix (n : ℕ) {p : ℕ} (lam : ℝ≥0) (v : Row p) : Measure (Fin n → Row p) :=
  Measure.pi (fun _ => plantedRow lam v)

instance (n : ℕ) {p : ℕ} (lam : ℝ≥0) (v : Row p) : IsProbabilityMeasure (plantedMatrix n lam v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => plantedRow lam v))

private theorem map_noise_inner {p : ℕ} (w : Row p) (hw : ‖w‖ = 1) :
    (stdGaussian (Row p)).map (innerSL ℝ w) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hw]
  norm_num

private theorem map_noise_scores {n p : ℕ} (w : Row p) (hw : ‖w‖ = 1) :
    (noiseMatrix n p).map (fun x (i : Fin n) => innerSL ℝ w (x i)) = gaussianRows n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussian (Row p))
    (f := fun _ => innerSL ℝ w) (fun _ => (innerSL ℝ w).continuous.aemeasurable)
  simp_rw [map_noise_inner w hw] at h
  exact h

private theorem map_spike_inner {p : ℕ} (v : Row p) (hv : ‖v‖ = 1) (lam : ℝ≥0) :
    (plantedRow lam v).map (innerSL ℝ v) = gaussianReal 0 (1+lam) := by
  let μ := stdGaussian (Row p)
  let ν := gaussianReal 0 1
  let A : Row p × ℝ → ℝ := fun z => innerSL ℝ v z.1
  let B : Row p × ℝ → ℝ := fun z => sqrt (lam : ℝ)*z.2
  have hA : HasLaw A ν (μ.prod ν) := by
    refine ⟨by fun_prop, ?_⟩
    change (μ.prod ν).map ((innerSL ℝ v) ∘ Prod.fst) = ν
    rw [← Measure.map_map (innerSL ℝ v).continuous.measurable measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact map_noise_inner v hv
  have hY : HasLaw (fun z : Row p × ℝ => z.2) ν (μ.prod ν) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hB : HasLaw B (gaussianReal 0 lam) (μ.prod ν) := by
    have hb := gaussianReal_const_mul hY (sqrt (lam : ℝ))
    simpa [B, sq_sqrt lam.coe_nonneg] using hb
  have hi : IndepFun A B (μ.prod ν) := by
    have hprod : IndepFun (fun z : Row p × ℝ => z.1) (fun z => z.2) (μ.prod ν) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    exact hprod.comp (innerSL ℝ v).continuous.measurable (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hi hA hB
  unfold plantedRow
  rw [Measure.map_map (innerSL ℝ v).continuous.measurable (by fun_prop)]
  have hinner : innerSL ℝ v v = 1 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv]; norm_num
  have he : ((innerSL ℝ v) ∘ (fun z : Row p × ℝ => z.1 + (sqrt (lam : ℝ)*z.2) • v)) =
      A+B := by
    funext z
    change innerSL ℝ v (z.1 + (sqrt (lam : ℝ)*z.2) • v) =
      innerSL ℝ v z.1 + sqrt (lam : ℝ)*z.2
    rw [map_add, map_smul, hinner, smul_eq_mul, mul_one]
  rw [he]
  simpa using hsum

private theorem map_spike_scores {n p : ℕ} (v : Row p) (hv : ‖v‖ = 1) (lam : ℝ≥0) :
    (plantedMatrix n lam v).map (fun x (i : Fin n) => innerSL ℝ v (x i)) =
      (gaussianRows n).map (fun x i => sqrt (1+(lam : ℝ))*x i) := by
  have h₁ := Measure.pi_map_pi (μ := fun _ : Fin n => plantedRow lam v)
    (f := fun _ => innerSL ℝ v) (fun _ => (innerSL ℝ v).continuous.aemeasurable)
  have h₂ := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ (y : ℝ) => sqrt (1+(lam : ℝ))*y) (fun _ => by fun_prop)
  have hmap : (gaussianReal 0 1).map (fun y => sqrt (1+(lam : ℝ))*y) = gaussianReal 0 (1+lam) := by
    rw [gaussianReal_map_const_mul]
    simp [sq_sqrt (by positivity : 0 ≤ 1+(lam : ℝ))]
    congr 1
  simp_rw [map_spike_inner v hv lam] at h₁
  simp_rw [hmap] at h₂
  exact h₁.trans h₂.symm

/-- The scan rejects exactly when some signed sparse direction's sample
variance exceeds the printed midpoint. -/
def rejects (n p k : ℕ) (lam : ℝ) : Set (Fin n → Row p) :=
  ⋃ s : SpikeIndex p k, {x | (n : ℝ)*(1+lam/2) < rowEnergy (fun i => innerSL ℝ (spikeVector s) (x i))}

private theorem threshold_measurable (n : ℕ) (lam : ℝ) :
    MeasurableSet {y : Fin n → ℝ | (n : ℝ)*(1+lam/2) < rowEnergy y} :=
  measurableSet_lt measurable_const (by unfold rowEnergy; fun_prop)

/-- Proposition 1's exact finite-sample type-I bound for the full signed scan. -/
theorem scan_typeI (n p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    (noiseMatrix n p).real (rejects n p k lam) ≤
      exp (k*log (2*exp 1*p/k) - n*lam^2/(16+8*lam)) := by
  have hp (s : SpikeIndex p k) :
      (noiseMatrix n p).real {x | (n : ℝ)*(1+lam/2) < rowEnergy (fun i => innerSL ℝ (spikeVector s) (x i))} ≤
        exp (-(n : ℝ)*lam^2/(16+8*lam)) := by
    let f : (Fin n → Row p) → Fin n → ℝ := fun x i => innerSL ℝ (spikeVector s) (x i)
    let E : Set (Fin n → ℝ) := {y | (n : ℝ)*(1+lam/2) < rowEnergy y}
    change (noiseMatrix n p).real (f ⁻¹' E) ≤ _
    have hf : Measurable f := by unfold f; fun_prop
    have hm : (noiseMatrix n p).map f = gaussianRows n :=
      map_noise_scores (spikeVector s) (spikeVector_norm hk s)
    rw [← map_measureReal_apply hf (threshold_measurable n lam), hm]
    have hs : E ⊆ {y | (n : ℝ)*(1+lam/2) ≤ rowEnergy y} := by
      intro y hy
      change (n : ℝ)*(1+lam/2) ≤ rowEnergy y
      exact le_of_lt (show (n : ℝ)*(1+lam/2) < rowEnergy y from hy)
    exact (measureReal_mono hs).trans (scan_null_energy_tail n hlam)
  unfold rejects
  calc
    _ ≤ ∑ s : SpikeIndex p k, (noiseMatrix n p).real
      {x | (n : ℝ)*(1+lam/2) < rowEnergy (fun i => innerSL ℝ (spikeVector s) (x i))} :=
      measureReal_iUnion_fintype_le _
    _ ≤ (Fintype.card (SpikeIndex p k) : ℝ)*exp (-(n : ℝ)*lam^2/(16+8*lam)) := by
      simpa using sum_le_sum (fun s (_ : s ∈ univ) => hp s)
    _ ≤ _ := by
      rw [sub_eq_add_neg, exp_add, show -((n : ℝ)*lam^2/(16+8*lam)) =
        -(n : ℝ)*lam^2/(16+8*lam) by ring]
      exact mul_le_mul_of_nonneg_right (signedScan_card_bound hk hkp) (exp_nonneg _)

/-- Proposition 1's finite type-II bound, uniformly in the planted spike. -/
theorem scan_typeII_conditioned (n : ℕ) {p k : ℕ} (hk : 1 ≤ k) (s : SpikeIndex p k)
    {lam : ℝ≥0} (hlam : 0 < (lam : ℝ)) :
    (plantedMatrix n lam (spikeVector s)).real (rejects n p k lam)ᶜ ≤
      exp (-(n : ℝ)*(lam : ℝ)^2/(16*(1+(lam : ℝ))^2)) := by
  let v := spikeVector s
  let f : (Fin n → Row p) → Fin n → ℝ := fun x i => innerSL ℝ v (x i)
  let E : Set (Fin n → ℝ) := {y | rowEnergy y ≤ (n : ℝ)*(1+(lam : ℝ)/2)}
  let T : (Fin n → ℝ) → Fin n → ℝ := fun x i => sqrt (1+(lam : ℝ))*x i
  have hsub : (rejects n p k lam)ᶜ ⊆ f ⁻¹' E := by
    intro x hx
    change rowEnergy (f x) ≤ (n : ℝ)*(1+(lam : ℝ)/2)
    apply le_of_not_gt
    intro h
    apply hx
    exact Set.mem_iUnion.mpr ⟨s, h⟩
  have hE : MeasurableSet E := measurableSet_le (by unfold rowEnergy; fun_prop) measurable_const
  have hf : Measurable f := by unfold f; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  refine (measureReal_mono hsub).trans ?_
  rw [← map_measureReal_apply hf hE, map_spike_scores v (spikeVector_norm hk s) lam,
    map_measureReal_apply hT hE]
  have he : T ⁻¹' E = {x | (1+(lam : ℝ))*rowEnergy x ≤ (n : ℝ)*(1+(lam : ℝ)/2)} := by
    ext y
    have hh : rowEnergy (T y) = (1+(lam : ℝ))*rowEnergy y := by
      unfold rowEnergy T
      simp_rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 1+(lam : ℝ)), mul_sum]
    change rowEnergy (T y) ≤ _ ↔ _
    rw [hh]
    rfl
  rw [he]
  exact scan_planted_energy_tail n hlam

/-- Type-II error averaged over the uniform signed spike. -/
theorem scan_typeII (n p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) {lam : ℝ≥0}
    (hlam : 0 < (lam : ℝ)) :
    (∑ s : SpikeIndex p k, (plantedMatrix n lam (spikeVector s)).real (rejects n p k lam)ᶜ) /
      (Fintype.card (SpikeIndex p k) : ℝ) ≤ exp (-(n : ℝ)*(lam : ℝ)^2/(16*(1+(lam : ℝ))^2)) := by
  have hpos : 0 < (Fintype.card (SpikeIndex p k) : ℝ) := by
    rw [spikeIndex_card]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos hkp)
  apply (div_le_iff₀ hpos).2
  simpa [mul_comm] using sum_le_sum
    (fun s (_ : s ∈ (univ : Finset (SpikeIndex p k))) => scan_typeII_conditioned n hk s hlam)

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
