import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.EntropyBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Data.Fintype.BigOperators

/-! The identical-row channel with arbitrary Borel input laws. -/

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

noncomputable section

variable {n : ℕ}

/-- Probability that a standard Gaussian with mean shifted by t gives a
positive sign. -/
def gaussianPlus (t : ℝ) : ℝ := cdf (gaussianReal 0 1) t

private theorem gaussianPlus_mem (t : ℝ) : gaussianPlus t ∈ Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

private theorem gaussianPlus_measurable : Measurable gaussianPlus :=
  (monotone_cdf _).measurable

theorem gaussianPlus_neg (t : ℝ) : gaussianPlus (-t) = 1 - gaussianPlus t := by
  unfold gaussianPlus
  rw [cdf_eq_real, cdf_eq_real]
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hmap : γ.map (fun z => -z) = γ := by simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have he : (fun z : ℝ => -z) ⁻¹' Iic (-t) = Ici t := by ext z; simp
  change γ.real (Iic (-t)) = 1 - γ.real (Iic t)
  conv_lhs => rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
    he, ← measureReal_def]
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := γ) (a := t)),
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private theorem gaussianPlus_zero : gaussianPlus 0 = 1 / 2 := by
  have h := gaussianPlus_neg 0
  rw [neg_zero] at h
  linarith

/-- The received noiseless scalar for either of the two identical rows. -/
def rowReadout (a x : Fin n → ℝ) : ℝ := ∑ i, a i * x i

/-- The exact average-square power integrand. -/
def inputPower (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Conditional probability of a pair of independent quantized output
bits for the common readout t, as in equation (8). -/
def twoSignMass (p : ℝ) (y : Bool × Bool) : ℝ :=
  (if y.1 then p else 1 - p) * (if y.2 then p else 1 - p)

theorem twoSignMass_sum (p : ℝ) : ∑ y, twoSignMass p y = 1 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, twoSignMass]
  ring

private theorem twoSignEntropy_eq (p : ℝ) :
    (∑ y, negMulLog (twoSignMass p y)) = 2 * binEntropy p := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, twoSignMass, negMulLog_mul,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Mutual information of the identical-row channel in nats, given by
the entropy of the integrated four-point output law minus its mean
conditional entropy. -/
def identicalRowInformation (a : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) : ℝ :=
  (∑ y, negMulLog (∫ x, twoSignMass (gaussianPlus (rowReadout a x)) y ∂μ)) -
    2 * ∫ x, binEntropy (gaussianPlus (rowReadout a x)) ∂μ

/-- The conditional entropy of the factorized sign kernel is exactly
the integrand used in the capacity objective. -/
theorem identicalRowInformation_eq_kernelEntropy
    (a : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) :
    identicalRowInformation a μ =
      (∑ y, negMulLog (∫ x, twoSignMass (gaussianPlus (rowReadout a x)) y ∂μ)) -
        ∫ x, ∑ y, negMulLog (twoSignMass (gaussianPlus (rowReadout a x)) y) ∂μ := by
  unfold identicalRowInformation
  simp_rw [twoSignEntropy_eq, integral_const_mul]

/-- Average-power constrained capacity of the two identical rows. -/
def identicalRowCapacity (a : Fin n → ℝ) (P : ℝ) : ℝ :=
  sSup {I | ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧
    Integrable inputPower μ ∧ (∫ x, inputPower x ∂μ) ≤ P ∧ I = identicalRowInformation a μ}

private theorem rowPlus_measurable (a : Fin n → ℝ) :
    Measurable (fun x => gaussianPlus (rowReadout a x)) := by
  apply gaussianPlus_measurable.comp
  unfold rowReadout
  fun_prop

private theorem prob_integrable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
  exact (hr x).2

private theorem condEntropy_integrable (a : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun x => binEntropy (gaussianPlus (rowReadout a x))) μ := by
  refine Integrable.of_bound (binEntropy_continuous.measurable.comp (rowPlus_measurable a)).aestronglyMeasurable
    (log 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (binEntropy_nonneg (gaussianPlus_mem _).1 (gaussianPlus_mem _).2)]
  exact binEntropy_le_log_two

/-- Upper bound for every probability distribution on the entire input
space, independently of the power budget. -/
theorem identicalRowInformation_le (a : Fin n → ℝ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    identicalRowInformation a μ ≤ log (17 / 8) := by
  let p (x : Fin n → ℝ) := gaussianPlus (rowReadout a x)
  let u := ∫ x, (p x)^2 ∂μ
  let v := ∫ x, (1 - p x)^2 ∂μ
  let z := ∫ x, p x * (1 - p x) ∂μ
  have hp := rowPlus_measurable a
  have hp0 (x : Fin n → ℝ) : 0 ≤ p x := (gaussianPlus_mem _).1
  have hp1 (x : Fin n → ℝ) : p x ≤ 1 := (gaussianPlus_mem _).2
  have hv0 (x : Fin n → ℝ) : 0 ≤ 1 - p x := sub_nonneg.mpr (hp1 x)
  have huI : Integrable (fun x => (p x)^2) μ :=
    prob_integrable (hp.pow_const 2) (fun x => ⟨sq_nonneg _, pow_le_one₀ (hp0 x) (hp1 x)⟩)
  have hvI : Integrable (fun x => (1 - p x)^2) μ :=
    prob_integrable ((measurable_const.sub hp).pow_const 2) (fun x =>
      ⟨sq_nonneg _, pow_le_one₀ (hv0 x) (by linarith [hp0 x])⟩)
  have hzI : Integrable (fun x => p x * (1 - p x)) μ :=
    prob_integrable (hp.mul (measurable_const.sub hp)) (fun x =>
      ⟨mul_nonneg (hp0 x) (hv0 x), mul_le_one₀ (hp1 x) (hv0 x) (by linarith [hp0 x])⟩)
  have hu : 0 ≤ u := integral_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hz : 0 ≤ z := integral_nonneg fun x => mul_nonneg (hp0 x) (hv0 x)
  have hsum : u + v + 2 * z = 1 := by
    dsimp [u, v, z]
    have hAdd := integral_add (huI.add hvI) (hzI.const_mul 2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hAdd
    rw [← integral_const_mul, ← integral_add huI hvI, ← hAdd]
    have he : (fun x => (p x)^2 + (1 - p x)^2 + 2 * (p x * (1 - p x))) = fun _ => 1 := by
      funext x
      ring
    simp [he]
  have hq : 2*z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hH := strictConcaveOn_negMulLog.concaveOn.2 (show u ∈ Ici 0 from hu) (show v ∈ Ici 0 from hv)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hH
  have hs : (1 / 2 : ℝ) * u + (1 / 2) * v = (1 - 2*z) * (1/2) := by linarith
  have hEnt : negMulLog u + negMulLog v + 2 * negMulLog z ≤ log 2 + binEntropy (2*z) := by
    rw [hs, negMulLog_mul] at hH
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 2*z=z*2 by ring, negMulLog_mul]
    have hhalf : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by norm_num [negMulLog, log_div]; ring
    have htwo : negMulLog 2 = -2 * log 2 := by simp [negMulLog]
    rw [hhalf] at hH
    rw [htwo, mul_comm z (2 : ℝ)]
    ring_nf at hH ⊢
    linarith only [hH]
  have hc : 4 * log 2 * z ≤ ∫ x, binEntropy (p x) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hzI.const_mul _) (condEntropy_integrable a μ)
    intro x
    convert binEntropy_ge_parabola (gaussianPlus_mem (rowReadout a x)) using 1 <;> ring
  have hcalc : identicalRowInformation a μ =
      negMulLog u + negMulLog v + 2 * negMulLog z - 2 * ∫ x, binEntropy (p x) ∂μ := by
    simp only [identicalRowInformation, Fintype.sum_prod_type, Fintype.sum_bool, twoSignMass, ite_true, Bool.false_eq_true, ite_false,
      ← pow_two, p, u, v, z]
    rw [show (fun x => (1 - gaussianPlus (rowReadout a x)) * gaussianPlus (rowReadout a x)) =
      (fun x => gaussianPlus (rowReadout a x) * (1 - gaussianPlus (rowReadout a x))) by funext x; ring]
    ring
  rw [hcalc]
  exact (show _ ≤ disagreementPotential (2*z) by unfold disagreementPotential; linarith).trans
    (disagreementPotential_le hq)

/-- The probability distribution with mass 2/17 at zero and mass 15/34
at each of two opposite signals. -/
def ternaryInput (w : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (2 / 17) • Measure.dirac 0 +
    ENNReal.ofReal (15 / 34) • Measure.dirac w + ENNReal.ofReal (15 / 34) • Measure.dirac (-w)

private instance ternaryInput_probability (w : Fin n → ℝ) : IsProbabilityMeasure (ternaryInput w) := by
  constructor
  simp only [ternaryInput, Measure.add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem ternaryInput_integral (w : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ x, f x ∂ternaryInput w = (2/17) * f 0 + (15/34) * f w + (15/34) * f (-w) := by
  have hi (x : Fin n → ℝ) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [ternaryInput, integral_add_measure ((hi 0 _).add_measure (hi w _)) (hi (-w) _),
    integral_add_measure (hi 0 _) (hi w _)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2/17),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 15/34), smul_eq_mul]

private theorem ternaryInput_integrable (w : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    Integrable f (ternaryInput w) := by
  have hi (x : Fin n → ℝ) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact ((hi 0 _).add_measure (hi w _)).add_measure (hi (-w) _)

private theorem power_nonneg (x : Fin n → ℝ) : 0 ≤ inputPower x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ternaryInput_power (w : Fin n → ℝ) :
    ∫ x, inputPower x ∂ternaryInput w = (15/17) * inputPower w := by
  rw [ternaryInput_integral]
  have hz : inputPower (0 : Fin n → ℝ) = 0 := by simp [inputPower]
  have hneg : inputPower (-w) = inputPower w := by simp [inputPower]
  rw [hz, hneg]
  ring

private theorem identicalRowCapacity_bdd (a : Fin n → ℝ) (P : ℝ) :
    BddAbove {I | ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧
      Integrable inputPower μ ∧ (∫ x, inputPower x ∂μ) ≤ P ∧ I = identicalRowInformation a μ} := by
  refine ⟨log (17 / 8), ?_⟩
  rintro _ ⟨μ, hμ, _, _, rfl⟩
  exact identicalRowInformation_le a μ

private theorem identicalRowCapacity_le (a : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    identicalRowCapacity a P ≤ log (17 / 8) := by
  unfold identicalRowCapacity
  apply csSup_le
  · have hdirac : IsProbabilityMeasure (Measure.dirac (0 : Fin n → ℝ)) := inferInstance
    refine ⟨_, Measure.dirac 0, hdirac, integrable_dirac (by simp), ?_, rfl⟩
    simpa [integral_dirac, inputPower] using hP
  · rintro _ ⟨μ, hμ, _, _, rfl⟩
    exact identicalRowInformation_le a μ

private theorem capacity_ge_ternary (a w : Fin n → ℝ) {P : ℝ}
    (hP : (15/17) * inputPower w ≤ P) :
    identicalRowInformation a (ternaryInput w) ≤ identicalRowCapacity a P := by
  exact le_csSup (identicalRowCapacity_bdd a P)
    ⟨ternaryInput w, inferInstance, ternaryInput_integrable w inputPower, by rwa [ternaryInput_power], rfl⟩

private theorem rowReadout_smul_self (a : Fin n → ℝ) (t : ℝ) :
    rowReadout a (t • a) = t * inputPower a := by
  unfold rowReadout inputPower
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem rowReadout_neg (a w : Fin n → ℝ) : rowReadout a (-w) = -rowReadout a w := by
  simp [rowReadout, Finset.sum_neg_distrib]

private theorem inputPower_pos {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < inputPower a := by
  refine lt_of_le_of_ne (power_nonneg a) (Ne.symm fun h => ha ?_)
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin n) _ => sq_nonneg (a i))).mp h
  funext i
  have hi := hh i (Finset.mem_univ i)
  change a i = 0
  nlinarith only [hi]

private theorem ternaryInformation_tendsto (a : Fin n → ℝ) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => identicalRowInformation a (ternaryInput (t • a)))
      atTop (𝓝 (log (17 / 8))) := by
  have hread : Tendsto (fun t : ℝ => rowReadout a (t • a)) atTop atTop := by
    simp_rw [rowReadout_smul_self, mul_comm _ (inputPower a)]
    exact (tendsto_const_mul_atTop_of_pos (inputPower_pos ha)).mpr tendsto_id
  have hplus : Tendsto (fun t : ℝ => gaussianPlus (rowReadout a (t • a))) atTop (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp hread
  have hminus : Tendsto (fun t : ℝ => gaussianPlus (rowReadout a (-(t • a)))) atTop (𝓝 0) := by
    simp_rw [rowReadout_neg, gaussianPlus_neg]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hplus
  have h0 : gaussianPlus (rowReadout a 0) = 1/2 := by simp [rowReadout, gaussianPlus_zero]
  have hmix (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun t : ℝ => ∫ x, f (gaussianPlus (rowReadout a x)) ∂ternaryInput (t • a)) atTop
        (𝓝 ((2/17)*f (1/2) + (15/34)*f 1 + (15/34)*f 0)) := by
    simp_rw [ternaryInput_integral, h0]
    have h₁ := ((hf.tendsto 1).comp hplus).const_mul (15/34 : ℝ)
    have h₂ := ((hf.tendsto 0).comp hminus).const_mul (15/34 : ℝ)
    exact (tendsto_const_nhds.add h₁).add h₂
  have hm (y : Bool × Bool) :
      (2/17 : ℝ) * twoSignMass (1/2) y + (15/34)*twoSignMass 1 y + (15/34)*twoSignMass 0 y =
        if y.1 = y.2 then 8/17 else 1/34 := by
    rcases y with ⟨i, j⟩
    cases i <;> cases j <;> norm_num [twoSignMass]
  have hOut (y : Bool × Bool) :
      Tendsto (fun t : ℝ => negMulLog (∫ x, twoSignMass (gaussianPlus (rowReadout a x)) y
        ∂ternaryInput (t • a))) atTop (𝓝 (negMulLog (if y.1 = y.2 then 8/17 else 1/34))) := by
    rw [← hm]
    apply continuous_negMulLog.continuousAt.tendsto.comp
    exact hmix (twoSignMass · y) (by rcases y with ⟨i,j⟩; cases i <;> cases j <;>
      simp only [twoSignMass, ite_true, ite_false, Bool.false_eq_true] <;> fun_prop)
  have hCond := hmix binEntropy binEntropy_continuous
  rw [show binEntropy (1/2) = log 2 by simpa using binEntropy_two_inv] at hCond
  simp only [binEntropy_one, binEntropy_zero, mul_zero, add_zero] at hCond
  have hSum : Tendsto (fun t : ℝ => ∑ y : Bool × Bool,
          negMulLog (∫ x, twoSignMass (gaussianPlus (rowReadout a x)) y ∂ternaryInput (t • a)))
        atTop (𝓝 (∑ y : Bool × Bool, negMulLog (if y.1 = y.2 then 8/17 else 1/34))) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    exact ((hOut (true, true)).add (hOut (true, false))).add
      ((hOut (false, true)).add (hOut (false, false)))
  have h := hSum.sub (hCond.const_mul 2)
  have heLim :
      (∑ y : Bool × Bool, negMulLog (if y.1 = y.2 then 8/17 else 1/34)) - 2 * ((2/17) * log 2) =
        log (17 / 8) := by
    rw [← disagreementPotential_at_optimum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true,
      if_false, if_true, disagreementPotential]
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show (8 / 17 : ℝ) = (1 - 1/17) * (1/2) by norm_num, show (1 / 34 : ℝ) = (1/17) * (1/2) by norm_num]
    simp only [negMulLog_mul]
    have hhalf : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by norm_num [negMulLog, log_div]; ring
    rw [hhalf]
    ring
  rwa [heLim] at h

/-- Proposition 1. Every identical pair of nonzero rows has the exact
high-power limit ln(17/8) nats. The upper bound includes all Borel input
laws, and the limiting lower bound uses the stated ternary weights. -/
theorem identicalRowCapacity_tendsto (a : Fin n → ℝ) (ha : a ≠ 0) :
    Tendsto (identicalRowCapacity a) atTop (𝓝 (log (17 / 8))) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨t, ht⟩ := ((ternaryInformation_tendsto a ha).eventually (lt_mem_nhds hl)).exists
    filter_upwards [eventually_ge_atTop ((15/17) * inputPower (t • a))] with P hP
    exact ht.trans_le (capacity_ge_ternary a _ hP)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
    exact (identicalRowCapacity_le a hP).trans_lt hu

/-- The noiseless range of two identical nonzero rows meets exactly
the all-positive and the all-negative open orthants. -/
theorem identicalRows_openOrthants (a : Fin n → ℝ) (ha : a ≠ 0) :
    {y : Bool × Bool | ∃ x : Fin n → ℝ,
      (if y.1 then 0 < rowReadout a x else rowReadout a x < 0) ∧
      (if y.2 then 0 < rowReadout a x else rowReadout a x < 0)} =
      {(true, true), (false, false)} := by
  have hread : 0 < rowReadout a a := by
    have h := rowReadout_smul_self a 1
    rw [one_smul, one_mul] at h
    rw [h]
    exact inputPower_pos ha
  have hread' : rowReadout a (-a) < 0 := by
    rw [rowReadout_neg]
    exact neg_lt_zero.mpr hread
  ext y
  rcases y with ⟨i,j⟩
  cases i <;> cases j <;> simp
  · exact ⟨-a, hread'⟩
  · exact fun _ h => h.le
  · exact fun _ h => h.le
  · exact ⟨a, hread⟩

/-- The high-SNR limit strictly exceeds the logarithm of the two
intersected open orthants. -/
theorem identicalRow_limit_gt_log_two : log 2 < log (17 / 8) :=
  log_lt_log (by norm_num) (by norm_num)

/-- The same high-power limit in bits. -/
theorem identicalRowCapacity_tendsto_bits (a : Fin n → ℝ) (ha : a ≠ 0) :
    Tendsto (fun P => identicalRowCapacity a P / log 2)
      atTop (𝓝 (log (17 / 8) / log 2)) :=
  (identicalRowCapacity_tendsto a ha).div_const _

end
end InfoTheory.PaperProofs.OneBitMimoConstellations
