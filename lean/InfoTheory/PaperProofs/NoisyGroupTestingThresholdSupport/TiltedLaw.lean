import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltOptimizer
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedMaximal
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli

/-! The independent three-valued deletion walk and its tilted product law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem symmetricTiltNormalizer_pos {p q s : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) :
    0 < tiltNormalizer p q s := by
  rw [normalizer_eq]
  have hP : 0 < 1-p := by linarith [hp.2]
  have hm : 0 < upMass p s + downMass p s :=
    add_pos (mul_pos hP (Real.exp_pos _)) (mul_pos hp.1 (Real.exp_pos _))
  by_cases hz : q = 0
  · simp [hz]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq.2)
      (mul_pos (lt_of_le_of_ne hq.1 (Ne.symm hz)) hm)

private theorem symmetricTiltStep_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    0 < logLikelihoodStep p :=
  Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))

private theorem symmetricTiltMass_half {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    upMass p (1/2) = downMass p (1/2) := by
  have hP : 0 < 1-p := by linarith [hp.2]
  unfold upMass downMass
  calc
    _ = p * (Real.exp (logLikelihoodStep p) * Real.exp (-(1/2) * logLikelihoodStep p)) := by
      rw [logLikelihoodStep, Real.exp_log (div_pos hP hp.1)]
      field_simp [hp.1.ne']
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem symmetricTiltMass_order {p s : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hs : s ≤ 1/2) : downMass p s ≤ upMass p s := by
  have hl := (symmetricTiltStep_pos hp).le
  have hP : 0 ≤ 1-p := by linarith [hp.2]
  calc
    _ ≤ downMass p (1/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hl)) hp.1.le
    _ = upMass p (1/2) := (symmetricTiltMass_half hp).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs) hl)) hP

/-- Inactive, positive, and negative increments of the deletion log likelihood. -/
noncomputable def deletionWalkStep (p : ℝ) (z : Fin 3) : ℝ :=
  if z = 0 then 0 else if z = 1 then logLikelihoodStep p else -logLikelihoodStep p

/-- Normalized row masses under the symmetric exponential tilt. -/
noncomputable def deletionTiltRowMass (p q s : ℝ) (z : Fin 3) : ℝ :=
  (if z = 0 then 1-q else if z = 1 then q*upMass p s else q*downMass p s) /
    tiltNormalizer p q s

private theorem deletionTiltRowMass_nonneg {p q s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hq : q ∈ Icc (0 : ℝ) 1) (z : Fin 3) : 0 ≤ deletionTiltRowMass p q s z := by
  have hP : 0 ≤ 1-p := by linarith [hp.2]
  have hn := symmetricTiltNormalizer_pos (s := s) hp hq
  unfold deletionTiltRowMass
  apply div_nonneg _ hn.le
  split_ifs
  · exact sub_nonneg.mpr hq.2
  · exact mul_nonneg hq.1 (mul_nonneg hP (Real.exp_nonneg _))
  · exact mul_nonneg hq.1 (mul_nonneg hp.1.le (Real.exp_nonneg _))

private theorem deletionTiltRowMass_sum {p q s : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) :
    (∑ z : Fin 3, deletionTiltRowMass p q s z) = 1 := by
  have h := symmetricTiltNormalizer_pos (s := s) hp hq
  norm_num [Fin.sum_univ_succ, deletionTiltRowMass]
  rw [← add_div, ← add_div]
  apply (div_eq_iff h.ne').mpr
  rw [one_mul, normalizer_eq]
  ring

private noncomputable def deletionTiltRowLaw (p q s : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (deletionTiltRowMass p q s z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => deletionTiltRowMass_nonneg hp hq z),
      deletionTiltRowMass_sum hp hq, ENNReal.ofReal_one])

/-- Product law of all rows incident to an item, with the original law at zero tilt. -/
noncomputable def deletionTiltLaw {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) : Measure (Fin d → Fin 3) :=
  Measure.pi (fun j => (deletionTiltRowLaw p (q j) s hp (q j).property).toMeasure)

instance {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) : IsProbabilityMeasure (deletionTiltLaw p hp q s) := by
  unfold deletionTiltLaw
  infer_instance

private theorem deletionTiltRowLaw_real_singleton {p q s : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) (z : Fin 3) :
    (deletionTiltRowLaw p q s hp hq).toMeasure.real {z} = deletionTiltRowMass p q s z := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (deletionTiltRowMass_nonneg hp hq z)

theorem deletionTiltLaw_real_singleton {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) (z : Fin d → Fin 3) :
    (deletionTiltLaw p hp q s).real {z} = ∏ j, deletionTiltRowMass p (q j) s (z j) := by
  rw [measureReal_def, deletionTiltLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => deletionTiltRowLaw_real_singleton hp (q j).property (z j)

/-- With every row active and zero tilt, the two signed outcomes have the
Bernoulli noise law of the actual receiver. -/
theorem deletionTiltLaw_all_active {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    let b := bernoulliMeasure true false ⟨1-p, by linarith [hp.2], by linarith [hp.1]⟩
    deletionTiltLaw p hp (fun _ : Fin d => ⟨1, by norm_num⟩) 0 =
      Measure.map (fun (z : Fin d → Bool) j => if z j then (1 : Fin 3) else 2)
        (Measure.pi (fun _ : Fin d => b)) := by
  classical
  intro b
  let encode (z : Bool) : Fin 3 := if z then 1 else 2
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin d => b) (f := fun _ => encode)
    (fun _ => (measurable_of_countable encode).aemeasurable)
  unfold deletionTiltLaw
  change _ = (Measure.pi (fun _ : Fin d => b)).map (fun z j => encode (z j))
  rw [hmap]
  congr 1
  funext j
  apply Measure.ext_of_singleton
  intro z
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [deletionTiltRowLaw_real_singleton, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  change deletionTiltRowMass p 1 0 z = b.real _
  rw [bernoulliMeasure_real_apply _ (Set.to_countable _).measurableSet]
  have hn : tiltNormalizer p 1 0 = 1 := by simp [tiltNormalizer, tiltGain]
  fin_cases z <;> norm_num [deletionTiltRowMass, hn, upMass, downMass, unitInterval.symm,
    encode, Set.mem_preimage]

/-- Under the tilted product law the row increments are still independent. -/
theorem deletionTiltLaw_independent {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) :
    iIndepFun (fun (j : Fin d) (z : Fin d → Fin 3) => deletionWalkStep p (z j))
      (deletionTiltLaw p hp q s) := by
  exact iIndepFun_pi (X := fun _ => deletionWalkStep p)
    (fun _ => (measurable_of_countable _).aemeasurable)

/-- The exact derivative-matching mean under the tilted law. -/
theorem deletionTiltLaw_mean {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) (j : Fin d) :
    (∫ z, deletionWalkStep p (z j) ∂deletionTiltLaw p hp q s) =
      logMomentSlope p (q j) s := by
  change (∫ z, deletionWalkStep p (z j) ∂Measure.pi
    (fun i => (deletionTiltRowLaw p (q i) s hp (q i).property).toMeasure)) = _
  rw [integral_comp_eval ((measurable_of_countable _).aestronglyMeasurable),
    integral_fintype Integrable.of_finite]
  simp_rw [deletionTiltRowLaw_real_singleton hp (q j).property]
  norm_num [Fin.sum_univ_succ, deletionTiltRowMass, deletionWalkStep, logMomentSlope,
    smul_eq_mul]
  have h := symmetricTiltNormalizer_pos (s := s) hp (q j).property
  field_simp
  ring

theorem deletionTiltLaw_mean_nonneg {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ≤ 1/2) (j : Fin d) :
    0 ≤ ∫ z, deletionWalkStep p (z j) ∂deletionTiltLaw p hp q s := by
  rw [deletionTiltLaw_mean, logMomentSlope]
  exact div_nonneg (mul_nonneg (mul_nonneg (q j).property.1 (symmetricTiltStep_pos hp).le)
    (sub_nonneg.mpr (symmetricTiltMass_order hp hs)))
    (symmetricTiltNormalizer_pos hp (q j).property).le

/-- The derivative of the gain in the tilt coordinate. -/
theorem tiltGain_hasDeriv (p s : ℝ) :
    HasDerivAt (tiltGain p) (logLikelihoodStep p * (upMass p s-downMass p s)) s := by
  have hu := (((hasDerivAt_id s).neg.mul_const (logLikelihoodStep p)).exp).const_mul (1-p)
  have hd := (((hasDerivAt_id s).mul_const (logLikelihoodStep p)).exp).const_mul p
  convert ((hasDerivAt_const s (1 : ℝ)).sub hu).sub hd using 1
  · rfl
  · unfold upMass downMass
    simp only [id_eq, Pi.neg_apply]
    ring

/-- The gain derivative is strictly positive at every interior admissible tilt. -/
theorem tiltGain_slope_pos {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hs : s ∈ Ioo (0 : ℝ) (1/2)) :
    0 < logLikelihoodStep p * (upMass p s-downMass p s) := by
  apply mul_pos (symmetricTiltStep_pos hp)
  apply sub_pos.mpr
  have hl := symmetricTiltStep_pos hp
  have hlt : downMass p s < downMass p (1/2) := by
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs.2 hl)) hp.1
  rw [← symmetricTiltMass_half hp] at hlt
  have hle : upMass p (1/2) ≤ upMass p s :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs.2.le) hl.le)) (by linarith [hp.2])
  exact hlt.trans_le hle

theorem tiltGain_strictMono {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    StrictMonoOn (tiltGain p) (Icc 0 (1/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (tiltGain_hasDeriv p x).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(tiltGain_hasDeriv p s).deriv]
  exact tiltGain_slope_pos hp hs

private theorem tiltGain_zero (p : ℝ) : tiltGain p 0 = 0 := by
  unfold tiltGain
  simp

theorem tiltGain_half_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    0 < tiltGain p (1/2) := by
  rw [← tiltGain_zero p]
  exact tiltGain_strictMono hp (by norm_num) (by norm_num) (by norm_num)

private theorem tiltGain_nonneg {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hs : s ∈ Icc (0 : ℝ) (1/2)) : 0 ≤ tiltGain p s := by
  rw [← tiltGain_zero p]
  exact (tiltGain_strictMono hp).monotoneOn (by norm_num) hs hs.1

/-- An allowed tilt has nonnegative gain strictly below one. -/
theorem tiltGain_mem_Ico {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hs : s ∈ Icc (0 : ℝ) (1/2)) : tiltGain p s ∈ Ico (0 : ℝ) 1 := by
  refine ⟨tiltGain_nonneg hp hs, ?_⟩
  unfold tiltGain
  have hp' : 0 < 1-p := by linarith [hp.2]
  have h₁ := mul_pos hp' (Real.exp_pos (-s*logLikelihoodStep p))
  have h₂ := mul_pos hp.1 (Real.exp_pos (s*logLikelihoodStep p))
  linarith

/-- An interior tilt gives a strictly positive gain below one. -/
theorem tiltGain_mem_Ioo {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hs : s ∈ Ioo (0 : ℝ) (1/2)) : tiltGain p s ∈ Ioo (0 : ℝ) 1 := by
  have hs' : s ∈ Icc (0 : ℝ) (1/2) := ⟨hs.1.le,hs.2.le⟩
  refine ⟨?_, (tiltGain_mem_Ico hp hs').2⟩
  rw [← tiltGain_zero p]
  exact tiltGain_strictMono hp (by norm_num) hs' hs.1

private theorem deletionTiltRowMass_untilt {p q s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hq : q ∈ Icc (0 : ℝ) 1) (z : Fin 3) :
    deletionTiltRowMass p q 0 z =
      deletionTiltRowMass p q s z * Real.exp (s*deletionWalkStep p z-logMoment p s q) := by
  have hn := symmetricTiltNormalizer_pos (s := s) hp hq
  have hZ : tiltNormalizer p q 0 = 1 := by simp [tiltNormalizer, tiltGain_zero]
  have he : Real.exp (-(logMoment p s q)) = tiltNormalizer p q s := by
    unfold logMoment tiltNormalizer at *
    rw [neg_neg, Real.exp_log hn]
  rw [sub_eq_add_neg, Real.exp_add, he]
  fin_cases z <;> norm_num [deletionTiltRowMass, deletionWalkStep, hZ, upMass, downMass] <;>
    field_simp [hn.ne'] <;> simp only [neg_mul, Real.exp_neg] <;> field_simp <;> ring

/-- Undo the exponential tilt on every point of the actual finite product law. -/
theorem deletionTiltLaw_untilt {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) (s : ℝ) (z : Fin d → Fin 3) :
    (deletionTiltLaw p hp q 0).real {z} =
      (deletionTiltLaw p hp q s).real {z} *
        Real.exp (s*(∑ j, deletionWalkStep p (z j)) - ∑ j, logMoment p s (q j)) := by
  rw [deletionTiltLaw_real_singleton, deletionTiltLaw_real_singleton]
  conv_lhs => arg 2; ext j; rw [deletionTiltRowMass_untilt hp (q j).property]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem deletionTiltRowLaw_variance_le {p q s : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    variance (deletionWalkStep p) (deletionTiltRowLaw p q s hp hq).toMeasure ≤
      (logLikelihoodStep p)^2*q := by
  let m := (deletionTiltRowLaw p q s hp hq).toMeasure
  let u := upMass p s + downMass p s
  let Z := tiltNormalizer p q s
  have hZ : 0 < Z := symmetricTiltNormalizer_pos (s := s) hp hq
  have hgain := tiltGain_nonneg hp hs
  have hu : u ≤ 1 := by
    unfold u upMass downMass
    unfold tiltGain at hgain
    linarith
  have huZ : u ≤ Z := by
    rw [show Z = (1-q)+q*u from normalizer_eq _ _ _]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hu)]
  have h2 : (∫ z, deletionWalkStep p z ^ 2 ∂m) =
      ((logLikelihoodStep p)^2*q)*u/Z := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [show ∀ z : Fin 3, m.real {z} = deletionTiltRowMass p q s z from
      deletionTiltRowLaw_real_singleton hp hq]
    norm_num [Fin.sum_univ_succ, deletionTiltRowMass, deletionWalkStep, smul_eq_mul]
    dsimp only [Z, u]
    field_simp [show tiltNormalizer p q s ≠ 0 from hZ.ne']
  change variance (deletionWalkStep p) m ≤ _
  calc
    _ ≤ ∫ z, deletionWalkStep p z ^ 2 ∂m := by
      simpa only [Pi.pow_apply] using
        (variance_le_expectation_sq (μ := m) (measurable_of_countable (deletionWalkStep p)).aestronglyMeasurable)
    _ = _ := h2
    _ ≤ _ := (div_le_iff₀ hZ).mpr
      (mul_le_mul_of_nonneg_left huZ (mul_nonneg (sq_nonneg _) hq.1))

/-- The tilted variance budget via the summed empty-pool probabilities. -/
theorem deletionTiltLaw_variance_bound {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    variance (fun z => ∑ j, deletionWalkStep p (z j)) (deletionTiltLaw p hp q s) ≤
      (logLikelihoodStep p)^2 * ∑ j, (q j : ℝ) := by
  let m (i : Fin d) := (deletionTiltRowLaw p (q i) s hp (q i).property).toMeasure
  have hm (i : Fin d) : MemLp (deletionWalkStep p) 2 (m i) := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (logLikelihoodStep p)
      (Eventually.of_forall fun z => ?_)
    have hn := (symmetricTiltStep_pos hp).le
    fin_cases z <;> norm_num [Real.norm_eq_abs, deletionWalkStep, abs_of_nonneg hn, hn]
  have h := variance_sum_pi (μ := m) (X := fun _ => deletionWalkStep p) hm
  have heq : (∑ j : Fin d, fun z : Fin d → Fin 3 => deletionWalkStep p (z j)) =
      fun z : Fin d → Fin 3 => ∑ j, deletionWalkStep p (z j) := by
    funext z
    simp only [Finset.sum_apply]
  rw [heq] at h
  change variance (fun z => ∑ j, deletionWalkStep p (z j)) (Measure.pi m) ≤ _
  rw [h, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => deletionTiltRowLaw_variance_le hp (q j).property hs

theorem deletionTiltLaw_variance_budget {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) {s L : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2))
    (hL : (∑ j, logMoment p (1/2) (q j)) ≤ L) :
    variance (fun z => ∑ j, deletionWalkStep p (z j)) (deletionTiltLaw p hp q s) ≤
      (logLikelihoodStep p)^2 / tiltGain p (1/2) * L := by
  have ha := tiltGain_half_pos hp
  have hsum : tiltGain p (1/2) * (∑ j, (q j : ℝ)) ≤ L := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum ?_).trans hL
    intro j _
    have h := Real.log_le_sub_one_of_pos (symmetricTiltNormalizer_pos (s := (1/2)) hp (q j).property)
    unfold logMoment
    unfold tiltNormalizer at h
    linarith
  apply (deletionTiltLaw_variance_bound p hp q hs).trans
  have h : (∑ j, (q j : ℝ)) ≤ L / tiltGain p (1/2) :=
    (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  calc
    _ ≤ (logLikelihoodStep p)^2 * (L / tiltGain p (1/2)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- Selection of the tilt by matching the exact tilted drift. -/
theorem deletionTiltLaw_exists_driftMatch {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∃ s ∈ Icc (0 : ℝ) (1/2), (∑ j, logMomentSlope p (q j) s) ≤ a ∧
      (s = 0 ∨ (∑ j, logMomentSlope p (q j) s) = a) := by
  let m (s : ℝ) := ∑ j, logMomentSlope p (q j) s
  have hhalf : m (1/2) = 0 := by
    unfold m
    apply Finset.sum_eq_zero
    intro j _
    rw [logMomentSlope, symmetricTiltMass_half hp]; simp
  have hcont : Continuous m := by
    apply continuous_finsetSum
    intro j _
    unfold logMomentSlope
    have hZ : Continuous (tiltNormalizer p (q j)) := by
      unfold tiltNormalizer tiltGain
      fun_prop
    apply Continuous.div _ hZ (fun _ => (symmetricTiltNormalizer_pos hp (q j).property).ne')
    unfold upMass downMass
    fun_prop
  by_cases h : m 0 ≤ a
  · exact ⟨0, by norm_num, h, Or.inl rfl⟩
  · have ha' : a ∈ Icc (m (1/2)) (m 0) := by rw [hhalf]; exact ⟨ha.le, (lt_of_not_ge h).le⟩
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/2)
      hcont.continuousOn ha'
    exact ⟨s, hs, hsa.le, Or.inr hsa⟩

/-- Each coordinate's supremum bounds its contribution at the same common tilt. -/
theorem deletionTiltBudget_bounds {d : ℕ} {θ p : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (q : Fin d → Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    (∑ j, logMoment p s (q j)) ≤
      (θ+s*(1-θ)) * ∑ j, deletionTiltMaximum θ p (q j) := by
  have hden (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (1/2)) : 0 < θ+v*(1-θ) :=
    add_pos_of_pos_of_nonneg hθ (mul_nonneg hv.1 (sub_nonneg.mpr hθ'.le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hc : ContinuousOn (normalizedLogMoment θ p (q j)) (Icc 0 (1/2)) := by
    have hZ : Continuous (tiltNormalizer p (q j)) := by
      unfold tiltNormalizer tiltGain
      fun_prop
    have hlog : Continuous (fun v => logMoment p v (q j)) := by
      change Continuous (fun v => -Real.log (tiltNormalizer p (q j) v))
      exact (hZ.log (fun _ => (symmetricTiltNormalizer_pos hp (q j).property).ne')).neg
    exact hlog.continuousOn.div (by fun_prop) (fun v hv => (hden v hv).ne')
  have hbound := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have h := le_csSup hbound
    (show normalizedLogMoment θ p (q j) s ∈ normalizedLogMoment θ p (q j) '' Icc 0 (1/2) from
      ⟨s, hs, rfl⟩)
  unfold deletionTiltMaximum
  rw [mul_comm, ← div_le_iff₀ (hden s hs)]
  exact h

open Lean in
run_cmd do
  for decl in #[``deletionWalkStep, ``deletionTiltRowMass, ``deletionTiltLaw,
      ``deletionTiltLaw_real_singleton, ``deletionTiltLaw_all_active, ``deletionTiltLaw_independent,
      ``deletionTiltLaw_mean, ``deletionTiltLaw_mean_nonneg, ``deletionTiltLaw_untilt,
      ``deletionTiltLaw_variance_bound, ``deletionTiltLaw_variance_budget,
      ``tiltGain_hasDeriv, ``tiltGain_slope_pos, ``tiltGain_strictMono, ``tiltGain_half_pos, ``tiltGain_mem_Ico,
      ``tiltGain_mem_Ioo, ``deletionTiltLaw_exists_driftMatch,
      ``deletionTiltBudget_bounds] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
