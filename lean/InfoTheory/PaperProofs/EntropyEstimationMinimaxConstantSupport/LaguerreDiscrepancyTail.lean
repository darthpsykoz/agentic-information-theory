import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Tactic

/-! The Laguerre equation and the weighted integration by parts used to
control the mixed-Poisson discrepancy. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ContDiff ENNReal Nat NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def shiftedLaguerreCoeff (k r m : ℕ) (u : ℝ) : ℝ :=
  (k.choose (m+r) : ℝ) * ((-u)^m / (m ! : ℝ))

private noncomputable def shiftedLaguerre (k r : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k+1), shiftedLaguerreCoeff k r m u

private theorem shiftedLaguerre_zero (k : ℕ) (u : ℝ) :
    shiftedLaguerre k 0 u = ordinaryLaguerre k u := rfl

private theorem shiftedLaguerreCoeff_succ_hasDerivAt (k r m : ℕ) (u : ℝ) :
    HasDerivAt (shiftedLaguerreCoeff k r (m+1)) (-shiftedLaguerreCoeff k (r+1) m u) u := by
  have h := (((hasDerivAt_id u).neg.pow (m+1)).div_const ((m+1)! : ℝ)).const_mul
    (k.choose (m+1+r) : ℝ)
  convert h using 1
  · rfl
  · simp only [shiftedLaguerreCoeff, Pi.neg_apply, id_eq, Nat.add_sub_cancel_right,
      Nat.factorial_succ, Nat.cast_mul, show m+1+r = m+(r+1) by omega]
    push_cast
    field_simp

private theorem shiftedLaguerre_hasDerivAt (k r : ℕ) (u : ℝ) :
    HasDerivAt (shiftedLaguerre k r) (-shiftedLaguerre k (r+1) u) u := by
  have hzero : HasDerivAt (shiftedLaguerreCoeff k r 0) 0 u := by
    rw [show shiftedLaguerreCoeff k r 0 = (fun _ => (k.choose r : ℝ)) by
      funext x
      simp [shiftedLaguerreCoeff]]
    exact hasDerivAt_const u (k.choose r : ℝ)
  have h := HasDerivAt.fun_sum (u := Finset.range (k+1))
    (A := fun m => shiftedLaguerreCoeff k r m)
    (A' := fun m => m.casesOn 0 fun j => -shiftedLaguerreCoeff k (r+1) j u)
    (fun m _ => by cases m with
      | zero => exact hzero
      | succ m => exact shiftedLaguerreCoeff_succ_hasDerivAt k r m u)
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ', shiftedLaguerre, Finset.sum_range_succ]
  have hz : shiftedLaguerreCoeff k (r+1) k u = 0 := by
    simp [shiftedLaguerreCoeff, Nat.choose_eq_zero_of_lt (show k < k+(r+1) by omega)]
  simp only [add_zero, ← Finset.sum_neg_distrib, hz]
  exact add_zero _

private theorem ordinaryLaguerre_contDiff (k : ℕ) : ContDiff ℝ ∞ (ordinaryLaguerre k) := by
  unfold ordinaryLaguerre
  fun_prop

private theorem mul_shiftedLaguerre_succ (k r : ℕ) (u : ℝ) :
    u * shiftedLaguerre k (r+1) u =
      - ∑ m ∈ Finset.range (k+1), (m : ℝ) * shiftedLaguerreCoeff k r m u := by
  unfold shiftedLaguerre
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hz : shiftedLaguerreCoeff k (r+1) k u = 0 := by
    simp [shiftedLaguerreCoeff, Nat.choose_eq_zero_of_lt (show k < k+(r+1) by omega)]
  simp only [hz, add_zero, Nat.cast_zero, zero_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [shiftedLaguerreCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show m+(r+1) = m+1+r by omega, pow_succ]
  field_simp

private theorem laguerre_coeff_recurrence {k m : ℕ} (hm : m ≤ k) :
    ((m : ℝ)+1) * (k.choose (m+1) : ℝ) + (m : ℝ) * (k.choose m : ℝ) =
      (k : ℝ) * (k.choose m : ℝ) := by
  have h : k.choose (m+1) * (m+1) + k.choose m * m = k.choose m * k := by
    rw [Nat.choose_succ_right_eq, ← Nat.mul_add, Nat.sub_add_cancel hm]
  exact_mod_cast (by simpa only [mul_comm] using h : (m+1) * k.choose (m+1) + m * k.choose m =
    k * k.choose m)

/-- The ordinary Laguerre differential equation, obtained from its finite
coefficient recurrence. -/
theorem ordinaryLaguerre_ode (k : ℕ) (u : ℝ) :
    u * deriv (deriv (ordinaryLaguerre k)) u +
      (1-u) * deriv (ordinaryLaguerre k) u + (k : ℝ) * ordinaryLaguerre k u = 0 := by
  have h₁ : deriv (ordinaryLaguerre k) = fun x => -shiftedLaguerre k 1 x := by
    funext x
    exact (shiftedLaguerre_hasDerivAt k 0 x).deriv
  have h₂ : deriv (deriv (ordinaryLaguerre k)) u = shiftedLaguerre k 2 u := by
    rw [h₁]
    change deriv (-shiftedLaguerre k 1) u = _
    simpa only [neg_neg] using (shiftedLaguerre_hasDerivAt k 1 u).neg.deriv
  rw [h₂, h₁, ← shiftedLaguerre_zero]
  calc
    _ = u * shiftedLaguerre k 2 u + u * shiftedLaguerre k 1 u -
          shiftedLaguerre k 1 u + (k : ℝ) * shiftedLaguerre k 0 u := by ring
    _ = ∑ m ∈ Finset.range (k+1),
        (-((m : ℝ) * shiftedLaguerreCoeff k 1 m u) -
          (m : ℝ) * shiftedLaguerreCoeff k 0 m u - shiftedLaguerreCoeff k 1 m u +
            (k : ℝ) * shiftedLaguerreCoeff k 0 m u) := by
      rw [mul_shiftedLaguerre_succ k 1, mul_shiftedLaguerre_succ k 0]
      unfold shiftedLaguerre
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm, sub_eq_add_neg]
    _ = 0 := Finset.sum_eq_zero fun m hm => by
      have h := laguerre_coeff_recurrence (Finset.mem_range_succ_iff.mp hm)
      simp only [shiftedLaguerreCoeff, add_zero]
      linear_combination -((-u)^m / (m ! : ℝ)) * h

/-- The divergence-form operator for the Laguerre polynomial on the t scale,
parameterized by the reciprocal scale. -/
noncomputable def laguerreWeightedOperator (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + (t-r) * deriv f t - r*t * deriv (deriv f) t

/-- The scaled polynomial is an eigenfunction of the weighted operator. -/
theorem laguerreWeightedOperator_eigenfunction {L : ℝ} (hL : L ≠ 0) (k : ℕ) (t : ℝ) :
    laguerreWeightedOperator L⁻¹ (fun x => ordinaryLaguerre k (L*x)) t =
      (k+1 : ℝ) * ordinaryLaguerre k (L*t) := by
  let P := ordinaryLaguerre k
  have hP := ordinaryLaguerre_contDiff k
  have h₁ : deriv (fun x => P (L*x)) = fun x => deriv P (L*x) * L := by
    funext x
    exact (((hP.differentiable (by norm_num)) (L*x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul L)).deriv.trans (by rw [mul_one])
  have hP' : Differentiable ℝ (deriv P) := (hP.iterate_deriv 1).differentiable (by norm_num)
  have h₂ : deriv (deriv (fun x => P (L*x))) t = deriv (deriv P) (L*t) * L^2 := by
    rw [h₁]
    have hd := (((hP' (L*t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul L)).mul_const L).deriv
    simpa only [Function.comp_def, id_eq, mul_one, pow_two, mul_assoc] using hd
  unfold laguerreWeightedOperator
  change P (L*t) + (t-L⁻¹) * deriv (fun x => P (L*x)) t -
    L⁻¹*t * deriv (deriv (fun x => P (L*x))) t = _
  rw [h₂, h₁]
  have h := ordinaryLaguerre_ode k (L*t)
  change (L*t) * deriv (deriv P) (L*t) + (1-L*t) * deriv P (L*t) +
    (k : ℝ) * P (L*t) = 0 at h
  field_simp
  linear_combination -h

private theorem laguerreWeightedOperator_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (laguerreWeightedOperator r f) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.iterate_deriv 1
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.iterate_deriv 1
  unfold laguerreWeightedOperator
  fun_prop

private theorem laguerreWeightedOperator_tsupport_subset (r : ℝ) (f : ℝ → ℝ) :
    tsupport (laguerreWeightedOperator r f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have h' : x ∉ tsupport (deriv f) := fun hh => h (tsupport_deriv_subset hh)
  have h₀ : f x = 0 := notMem_support.mp (fun hh => h (subset_closure hh))
  have he : laguerreWeightedOperator r f x = 0 := by
    simp [laguerreWeightedOperator, h₀, deriv_of_notMem_tsupport h, deriv_of_notMem_tsupport h']
  exact (notMem_support.mpr he) hx

private theorem zero_at_interval_endpoints {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hs : tsupport f ⊆ Icc a b) : f a = 0 ∧ f b = 0 := by
  have hz : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  have hIio : Iio a ⊆ {x | f x = 0} := by
    intro x hx
    exact notMem_support.mp fun h => (not_le.mpr hx) (hs (subset_closure h)).1
  have hIoi : Ioi b ⊆ {x | f x = 0} := by
    intro x hx
    exact notMem_support.mp fun h => (not_le.mpr hx) (hs (subset_closure h)).2
  exact ⟨closure_minimal hIio hz (by rw [closure_Iio]; exact mem_Iic.mpr (le_refl a)),
    closure_minimal hIoi hz (by rw [closure_Ioi]; exact mem_Ici.mpr (le_refl b))⟩

private noncomputable def laguerreWeight (L : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(L*t))

private noncomputable def laguerreFlux (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * laguerreWeight L t * deriv f t

private theorem laguerreFlux_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (L : ℝ) :
    ContDiff ℝ ∞ (laguerreFlux L f) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.iterate_deriv 1
  unfold laguerreFlux laguerreWeight
  fun_prop

private theorem laguerreWeightedOperator_divergence {L : ℝ} (hL : L ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    laguerreWeight L t * laguerreWeightedOperator L⁻¹ f t =
      laguerreWeight L t * f t - L⁻¹ * deriv (laguerreFlux L f) t := by
  have h := ((hasDerivAt_id t).const_mul L).neg.exp
  have hD : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hf.iterate_deriv 1).differentiable (by norm_num) t).hasDerivAt
  have he : deriv (laguerreFlux L f) t =
      (laguerreWeight L t + t * (laguerreWeight L t * -L)) * deriv f t +
        t * laguerreWeight L t * deriv (deriv f) t := by
    have hF := ((hasDerivAt_id t).mul h).mul hD
    have hd : deriv (laguerreFlux L f) t =
        (1 * laguerreWeight L t + t * (laguerreWeight L t * -(L * 1))) * deriv f t +
          t * laguerreWeight L t * deriv (deriv f) t := hF.deriv
    simpa only [one_mul, mul_one] using hd
  rw [he, laguerreWeightedOperator]
  field_simp
  ring

private theorem integral_mul_deriv_of_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    (∫ t in a..b, f t * deriv g t) =
      f b * g b - f a * g a - ∫ t in a..b, deriv f t * g t := by
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
  · exact fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt
  · exact fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt
  · exact (hf.iterate_deriv 1).continuous.intervalIntegrable a b
  · exact (hg.iterate_deriv 1).continuous.intervalIntegrable a b

/-- The interval pairing with the scaled Laguerre weight. -/
noncomputable def laguerrePairing (L a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, laguerreWeight L t * f t * g t

/-- Compact support of the first function supplies both vanished boundary terms
for the Laguerre adjoint transfer. -/
theorem laguerreWeightedOperator_adjoint {L a b : ℝ} (hL : L ≠ 0)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport f ⊆ Icc a b) :
    laguerrePairing L a b f (laguerreWeightedOperator L⁻¹ g) =
      laguerrePairing L a b (laguerreWeightedOperator L⁻¹ f) g := by
  let w := laguerreWeight L
  have hw : ContDiff ℝ ∞ w := by unfold w laguerreWeight; fun_prop
  let F := laguerreFlux L f
  let G := laguerreFlux L g
  have hF := laguerreFlux_contDiff hf L
  have hG := laguerreFlux_contDiff hg L
  have hends := zero_at_interval_endpoints hf.continuous hs
  have hDends : deriv f a = 0 ∧ deriv f b = 0 :=
    zero_at_interval_endpoints (hf.iterate_deriv 1).continuous (tsupport_deriv_subset.trans hs)
  have hFend₁ : laguerreFlux L f a = 0 := by simp only [laguerreFlux, hDends.1, mul_zero]
  have hFend₂ : laguerreFlux L f b = 0 := by simp only [laguerreFlux, hDends.2, mul_zero]
  have hcomm : (∫ t in a..b, f t * deriv G t) = ∫ t in a..b, g t * deriv F t := by
    rw [integral_mul_deriv_of_smooth hf hG, integral_mul_deriv_of_smooth hg hF]
    simp only [hends.1, hends.2, hFend₁, hFend₂, zero_mul, mul_zero, sub_zero, zero_sub]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change deriv f t * laguerreFlux L g t = deriv g t * laguerreFlux L f t
    unfold laguerreFlux
    ring
  have hi : IntervalIntegrable (fun t => w t * f t * g t) volume a b :=
    ((hw.continuous.mul hf.continuous).mul hg.continuous).intervalIntegrable _ _
  have hi₁ : IntervalIntegrable (fun t => L⁻¹ * (f t * deriv G t)) volume a b := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (hf.continuous.mul (hG.iterate_deriv 1).continuous)
  have hi₂ : IntervalIntegrable (fun t => L⁻¹ * (g t * deriv F t)) volume a b := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (hg.continuous.mul (hF.iterate_deriv 1).continuous)
  unfold laguerrePairing
  calc
    _ = ∫ t in a..b, w t * f t * g t - L⁻¹ * (f t * deriv G t) := by
      apply intervalIntegral.integral_congr
      intro t _
      have he := laguerreWeightedOperator_divergence hL hg t
      change w t * laguerreWeightedOperator L⁻¹ g t = w t * g t - L⁻¹ * deriv G t at he
      linear_combination f t * he
    _ = (∫ t in a..b, w t * f t * g t) - L⁻¹ * ∫ t in a..b, f t * deriv G t := by
      rw [intervalIntegral.integral_sub hi hi₁, intervalIntegral.integral_const_mul]
    _ = ∫ t in a..b, w t * f t * g t - L⁻¹ * (g t * deriv F t) := by
      rw [hcomm, intervalIntegral.integral_sub hi hi₂, intervalIntegral.integral_const_mul]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      have he := laguerreWeightedOperator_divergence hL hf t
      change w t * laguerreWeightedOperator L⁻¹ f t = w t * f t - L⁻¹ * deriv F t at he
      linear_combination -g t * he

/-- Transferring the operator repeatedly moves the full eigenvalue power onto
the weighted integral of a smooth witness. -/
theorem laguerrePairing_iterate_eigenfunction {L a b : ℝ} (hL : L ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a b) (k n : ℕ) :
    laguerrePairing L a b ((laguerreWeightedOperator L⁻¹)^[n] f)
        (fun t => ordinaryLaguerre k (L*t)) =
      (k+1 : ℝ)^n * laguerrePairing L a b f (fun t => ordinaryLaguerre k (L*t)) := by
  let P (t : ℝ) := ordinaryLaguerre k (L*t)
  have hP : ContDiff ℝ ∞ P := (ordinaryLaguerre_contDiff k).comp (by fun_prop)
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (laguerreWeightedOperator_contDiff hf L⁻¹)
      ((laguerreWeightedOperator_tsupport_subset _ _).trans hs),
      ← laguerreWeightedOperator_adjoint hL hf hP hs, pow_succ, mul_assoc]
    congr 1
    change laguerrePairing L a b f (laguerreWeightedOperator L⁻¹ P) =
      (k+1 : ℝ) * laguerrePairing L a b f P
    unfold laguerrePairing
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have he : laguerreWeightedOperator L⁻¹ P t = (k+1 : ℝ) * P t :=
      laguerreWeightedOperator_eigenfunction hL k t
    change laguerreWeight L t * f t * laguerreWeightedOperator L⁻¹ P t =
      (k+1 : ℝ) * (laguerreWeight L t * f t * P t)
    rw [he]
    ring

private noncomputable def laguerrePartialT (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0,1)

private theorem laguerrePartialT_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (laguerrePartialT F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem laguerrePartialT_eq_deriv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (r t : ℝ) :
    laguerrePartialT F (r,t) = deriv (fun x => F (r,x)) t := by
  have hd : HasDerivAt (fun x : ℝ => (r,x)) (0,1) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hF' := (hF.differentiable (by norm_num) (r,t)).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt t hF' hd).deriv.symm

private noncomputable def laguerreJointOperator (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F p + (p.2-p.1) * laguerrePartialT F p - p.1*p.2 * laguerrePartialT (laguerrePartialT F) p

private theorem laguerreJointOperator_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (laguerreJointOperator F) := by
  have h₁ := laguerrePartialT_contDiff hF
  have h₂ := laguerrePartialT_contDiff h₁
  unfold laguerreJointOperator
  fun_prop

private theorem laguerreJointOperator_apply {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (r t : ℝ) :
    laguerreJointOperator F (r,t) = laguerreWeightedOperator r (fun x => F (r,x)) t := by
  unfold laguerreJointOperator laguerreWeightedOperator
  rw [laguerrePartialT_eq_deriv hF, laguerrePartialT_eq_deriv (laguerrePartialT_contDiff hF)]
  have h : (fun x => laguerrePartialT F (r,x)) = deriv (fun x => F (r,x)) :=
    funext (laguerrePartialT_eq_deriv hF r)
  rw [h]

private theorem laguerreJointOperator_iterate {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (n : ℕ) :
    ContDiff ℝ ∞ ((laguerreJointOperator)^[n] (H ∘ Prod.snd)) ∧
      ∀ r t : ℝ, laguerreJointOperator^[n] (H ∘ Prod.snd) (r,t) =
        (laguerreWeightedOperator r)^[n] H t := by
  induction n with
  | zero => exact ⟨hH.comp contDiff_snd, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨laguerreJointOperator_contDiff ih.1, fun r t => by
      rw [laguerreJointOperator_apply ih.1]
      congr 1
      exact funext (ih.2 r)⟩

private theorem laguerreWeightedOperator_iterate_uniform {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (a b : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      |(laguerreWeightedOperator r)^[n] H t| ≤ M := by
  let F := (laguerreJointOperator)^[n] (H ∘ Prod.snd)
  have hF := laguerreJointOperator_iterate hH n
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b)) |>.bddAbove_image (f := fun p => |F p|)
      hF.1.continuous.abs.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r hr t ht => ?_⟩
  rw [← hF.2 r t]
  exact (hM ⟨(r,t), ⟨hr,ht⟩, rfl⟩).trans (le_max_left _ _)

private theorem laguerreWeight_laguerre_abs_le {L t : ℝ} (hSzego : SzegoLaguerreBound)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (k : ℕ) :
    |laguerreWeight L t * ordinaryLaguerre k (L*t)| ≤ Real.exp (-(L*t)/2) := by
  have hw : 0 < laguerreWeight L t := Real.exp_pos _
  rw [abs_mul, abs_of_pos hw]
  calc
    _ ≤ laguerreWeight L t * Real.exp ((L*t)/2) :=
      mul_le_mul_of_nonneg_left (ordinaryLaguerre_abs_le_exp hSzego k (mul_nonneg hL ht))
        (Real.exp_pos _).le
    _ = _ := by rw [laguerreWeight, ← Real.exp_add]; congr 1; ring

/-- The uniform count-discrepancy bound for the two mixed-Poisson priors.
This gives the stronger scale factor L in the prefactor before conversion
to the printed fifth-power bound. -/
theorem mixedPoissonMass_discrepancy_tail (σ : SignedMeasure ℝ≥0) (hSzego : SzegoLaguerreBound)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (common : Measure ℝ≥0) [IsFiniteMeasure common] {L : ℝ}, 1 ≤ L →
      ∀ k : ℕ,
        |mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) L k -
          mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) L k| ≤
            C * L * Real.exp (-(L*b)/2) / (k+1 : ℝ)^4 := by
  let H := poissonWitnessTransform σ
  have hs : tsupport H ⊆ Icc b B := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra ht'
    exact (notMem_support.mpr (hgap t ht')) ht
  obtain ⟨M,hM,hMbound⟩ := laguerreWeightedOperator_iterate_uniform hH b B 4
  refine ⟨2*M*(B-b), by positivity, ?_⟩
  intro common inst L hL k
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr : L⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hL₀).le, inv_le_one_of_one_le₀ hL⟩
  let P (t : ℝ) := ordinaryLaguerre k (L*t)
  let q := laguerrePairing L b B H P
  let q₄ := laguerrePairing L b B ((laguerreWeightedOperator L⁻¹)^[4] H) P
  have he : q₄ = (k+1 : ℝ)^4 * q :=
    laguerrePairing_iterate_eigenfunction hL₀.ne' hH hs k 4
  have hq₄ : |q₄| ≤ (M * Real.exp (-(L*b)/2)) * (B-b) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b) (b := B) (C := M * Real.exp (-(L*b)/2))
      (f := fun t => laguerreWeight L t * ((laguerreWeightedOperator L⁻¹)^[4] H) t * P t)
      ?_
    · simpa only [q₄, laguerrePairing, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbB)]
        using h
    intro t ht
    rw [uIoc_of_le hbB] at ht
    rw [Real.norm_eq_abs, mul_right_comm, abs_mul]
    have hp := laguerreWeight_laguerre_abs_le hSzego hL₀.le (hb.trans ht.1).le k
    have hu : Real.exp (-(L*t)/2) ≤ Real.exp (-(L*b)/2) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left ht.1.le hL₀.le
      linarith
    exact mul_le_mul (hp.trans hu) (hMbound L⁻¹ hr t ⟨ht.1.le,ht.2⟩) (abs_nonneg _)
      (Real.exp_pos _).le |>.trans_eq (mul_comm _ _)
  have hd := mixedPoissonMass_discrepancy σ common hL₀ hb hbB hgap k
  have hspectral : (∫ t in b..B, H t * Real.exp (-(L*t)) * ordinaryLaguerre k (L*t)) = q := by
    apply intervalIntegral.integral_congr
    intro t _
    change H t * Real.exp (-(L*t)) * ordinaryLaguerre k (L*t) =
      laguerreWeight L t * H t * P t
    rw [laguerreWeight, mul_comm (H t)]
  rw [hd, hspectral, abs_mul, abs_of_pos (show 0 < 2*L by positivity)]
  have hkn : 0 < (k+1 : ℝ)^4 := by positivity
  have hq : |q| = |q₄| / (k+1 : ℝ)^4 := by
    rw [he, abs_mul, abs_of_pos hkn]
    field_simp
  rw [hq]
  calc
    _ ≤ 2*L * ((M * Real.exp (-(L*b)/2)) * (B-b) / (k+1 : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq₄ hkn.le) (by positivity)
    _ = _ := by ring

/-- The countwise inequality in Lemma 7 at the manuscript's scale L = log S. -/
theorem mixedPoissonMass_discrepancy_tail_log (σ : SignedMeasure ℝ≥0) (hSzego : SzegoLaguerreBound)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (common : Measure ℝ≥0) [IsFiniteMeasure common] {S : ℝ}, 0 < S →
      1 ≤ Real.log S → ∀ k : ℕ,
        |mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) (Real.log S) k -
          mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) (Real.log S) k| ≤
            C * (1+Real.log S)^5 * S^(-b/2) / (k+1 : ℝ)^4 := by
  obtain ⟨C,hC,hCbound⟩ := mixedPoissonMass_discrepancy_tail σ hSzego hb hbB hgap hH
  refine ⟨C,hC,?_⟩
  intro common inst S hS hL k
  have haux : Real.log S ≤ (1+Real.log S)^5 := by
    calc
      _ ≤ (1+Real.log S)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hpow : Real.exp (-(Real.log S*b)/2) = S^(-b/2) := by
    rw [Real.rpow_def_of_pos hS]
    congr 1
    ring
  have h := hCbound common hL k
  rw [hpow] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux hC) (by positivity))
    (by positivity))

private theorem gammaPDF_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem paretoPDF_measurable (a r : ℝ) : Measurable (paretoPDF a r) :=
  (measurable_paretoPDFReal a r).ennreal_ofReal

private theorem gammaPDF_natShape_toReal (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (gammaPDF ((k : ℝ)+1) 1 x).toReal = poissonTest 1 k x := by
  rw [gammaPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity)]
  simp only [Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast,
    one_mul, poissonTest, div_one]
  ring

private theorem gamma_natShape_integral (k : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure ((k : ℝ)+1) 1) =
      ∫ x in Ioi (0 : ℝ), poissonTest 1 k x * f x := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (gammaPDF_measurable _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← setIntegral_univ]
  calc
    _ = ∫ x in Ici (0 : ℝ), (gammaPDF ((k : ℝ)+1) 1 x).toReal * f x := by
      change (∫ x in univ, (gammaPDF ((k : ℝ)+1) 1 x).toReal * f x) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      intro x hx
      rw [gammaPDF_of_neg (lt_of_not_ge hx.2), ENNReal.toReal_zero, zero_mul]
    _ = _ := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change (gammaPDF ((k : ℝ)+1) 1 x).toReal * f x = poissonTest 1 k x * f x
      rw [gammaPDF_natShape_toReal k x hx.le]

private theorem gamma_moment_integrand (k : ℕ) (x : ℝ) :
    poissonTest 1 k x * x = Real.exp (-x) * x^(k+1) / (k ! : ℝ) := by
  rw [poissonTest, div_one, pow_succ]
  ring

private theorem gamma_natShape_integrable_linear (k : ℕ) :
    Integrable (fun x : ℝ => x) (gammaMeasure ((k : ℝ)+1) 1) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' (gammaPDF_measurable _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integrableOn_univ]
  have h : IntegrableOn (fun x : ℝ => (gammaPDF ((k : ℝ)+1) 1 x).toReal * x) (Ioi 0) := by
    have hI : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(k+1) / (k ! : ℝ)) (Ioi 0) := by
      have hG := Real.GammaIntegral_convergent (s := ((k+1 : ℕ) : ℝ)+1) (by positivity)
      have hI' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(k+1)) (Ioi 0) := by
        simpa only [add_sub_cancel_right, Real.rpow_natCast] using hG
      exact hI'.div_const _
    apply hI.congr_fun _ measurableSet_Ioi
    intro x hx
    change _ = (gammaPDF ((k : ℝ)+1) 1 x).toReal * x
    rw [gammaPDF_natShape_toReal k x hx.le, gamma_moment_integrand]
  have hClosed := (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr h
  exact hClosed.of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
    (Filter.Eventually.of_forall fun x hx => by
      change (gammaPDF ((k : ℝ)+1) 1 x).toReal * x = 0
      rw [gammaPDF_of_neg (lt_of_not_ge hx.2), ENNReal.toReal_zero, zero_mul])

private theorem gamma_natShape_mean (k : ℕ) :
    (∫ x : ℝ, x ∂gammaMeasure ((k : ℝ)+1) 1) = (k : ℝ)+1 := by
  rw [gamma_natShape_integral]
  simp_rw [gamma_moment_integrand]
  rw [integral_div]
  have he := Real.Gamma_eq_integral (s := ((k+1 : ℕ) : ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at he
  simp only [add_sub_cancel_right, Real.rpow_natCast] at he
  rw [← he, Nat.factorial_succ, Nat.cast_mul]
  field_simp
  push_cast
  ring

set_option maxHeartbeats 500000 in
/-- Jensen's exact lower bound for the polynomial denominator under the
Gamma likelihood of a count. -/
theorem poissonTest_gamma_jensen {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (1 + L*(k+1))^(-5 : ℤ) ≤
      ∫ x in Ioi (0 : ℝ), poissonTest 1 k x * (1+L*x)^(-5 : ℤ) := by
  let μ := gammaMeasure ((k : ℝ)+1) 1
  let inst : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let f (x : ℝ) := 1+L*x
  let g (x : ℝ) := x^(-5 : ℤ)
  have hμ : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [show μ = volume.withDensity (gammaPDF ((k : ℝ)+1) 1) by rfl,
      ae_withDensity_iff (gammaPDF_measurable _ _)]
    exact Filter.Eventually.of_forall fun x hx => le_of_not_gt fun h =>
      hx (gammaPDF_of_neg h)
  have hconv : ConvexOn ℝ (Ici 1) g :=
    (convexOn_zpow (𝕜 := ℝ) (-5)).subset
      (fun _ hx => mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp hx))) (convex_Ici 1)
  have hgc : ContinuousOn g (Ici 1) := continuousOn_id.zpow₀ (-5)
    (fun _ hx => Or.inl (zero_lt_one.trans_le (mem_Ici.mp hx)).ne')
  have hfi : Integrable f μ := (integrable_const 1).add ((gamma_natShape_integrable_linear k).const_mul L)
  have hfs : ∀ᵐ x ∂μ, f x ∈ Ici 1 := hμ.mono fun x hx => by
    change 1 ≤ 1+L*x
    linarith [mul_nonneg hL.le hx]
  have hgi : Integrable (g ∘ f) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · have hg : Measurable g := by
        have he : g = (fun x : ℝ => (x^5)⁻¹) := by
          funext x
          exact zpow_neg x 5
        rw [he]
        fun_prop
      exact (hg.comp (by unfold f; fun_prop)).aestronglyMeasurable
    · filter_upwards [hfs] with x hx
      change 1 ≤ f x at hx
      change ‖(f x)^(-5 : ℤ)‖ ≤ 1
      rw [Real.norm_of_nonneg (zpow_nonneg (zero_le_one.trans hx) _), zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  have hmean : ∫ x, f x ∂μ = 1+L*((k : ℝ)+1) := by
    unfold f
    rw [integral_add (integrable_const _) ((gamma_natShape_integrable_linear k).const_mul L),
      integral_const_mul, gamma_natShape_mean, integral_const]
    simp
  have h := hconv.map_integral_le hgc isClosed_Ici hfs hfi hgi
  rw [hmean] at h
  exact h.trans_eq (gamma_natShape_integral k (fun x => (1+L*x)^(-5 : ℤ)))

/-- The manuscript's heavy-tailed law with density 4(1+y)^(-5) for y ≥ 0,
realized as the Pareto law of shape 4 and scale 1 shifted by 1. -/
noncomputable def entropyHeavyTail : Measure ℝ≥0 :=
  (paretoMeasure 1 4).map (fun x : ℝ => (x-1).toNNReal)

instance : IsProbabilityMeasure entropyHeavyTail := by
  let inst := isProbabilityMeasure_paretoMeasure (t := 1) (r := 4) (by norm_num) (by norm_num)
  unfold entropyHeavyTail
  infer_instance

private theorem entropyHeavyTail_mixedPoissonMass_integral {L : ℝ} (hL : 0 < L) (k : ℕ) :
    mixedPoissonMass entropyHeavyTail L k =
      4*L * ∫ x in Ioi (0 : ℝ), poissonTest 1 k x * (1+L*x)^(-5 : ℤ) := by
  let F (x : ℝ) := (4 : ℝ)*x^(-5 : ℤ) * poissonTest L k (x-1)
  let G (x : ℝ) := poissonTest 1 k x * (1+L*x)^(-5 : ℤ)
  have hf : Measurable (fun x : ℝ => (x - 1).toNNReal) := by fun_prop
  have hT : Continuous (fun y : ℝ≥0 => poissonTest L k y) := by unfold poissonTest; fun_prop
  unfold mixedPoissonMass entropyHeavyTail
  rw [integral_map hf.aemeasurable hT.aestronglyMeasurable]
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul (paretoPDF_measurable _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← setIntegral_univ]
  calc
    _ = ∫ x in Ici (1 : ℝ), (paretoPDF 1 4 x).toReal * poissonTest L k (x-1).toNNReal := by
      change (∫ x in univ, (paretoPDF 1 4 x).toReal * poissonTest L k (x-1).toNNReal) = _
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      intro x hx
      rw [paretoPDF_of_lt (lt_of_not_ge hx.2), ENNReal.toReal_zero, zero_mul]
    _ = ∫ x in Ioi (1 : ℝ), F x := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change (paretoPDF 1 4 x).toReal * poissonTest L k (x-1).toNNReal = F x
      have hx' : 1 ≤ x := hx.le
      have hx₀ : 0 < x := zero_lt_one.trans_le hx'
      rw [paretoPDF_of_le hx', ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal _ (sub_nonneg.mpr hx')]
      simp only [F, Real.one_rpow, mul_one, show -(4+1 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num,
        Real.rpow_intCast]
    _ = ∫ y in Ioi (0 : ℝ), 4 * G (y*L⁻¹) := by
      have hm := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).setIntegral_preimage_emb
        ((MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding) F (Ioi 1)
      have he : (fun x : ℝ => x+1) ⁻¹' Ioi 1 = Ioi 0 := by
        ext x
        change 1 < x+1 ↔ 0 < x
        constructor <;> intro h <;> linarith
      rw [← hm, he]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      change F (y+1) = 4 * G (y*L⁻¹)
      have hy : L*(y*L⁻¹) = y := by field_simp
      have htest : poissonTest L k y = poissonTest 1 k (y*L⁻¹) := by
        simp only [poissonTest, div_one, div_eq_mul_inv y L]
      unfold F G
      rw [add_sub_cancel_right, hy, htest, add_comm y 1]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_right_Ioi G 0 (inv_pos.mpr hL), inv_inv, zero_mul,
        smul_eq_mul, mul_assoc]

private theorem poissonTest_nonneg_mixture {L : ℝ} (hL : 0 < L) (k : ℕ) (y : ℝ≥0) :
    0 ≤ poissonTest L k y := by
  unfold poissonTest
  positivity

private theorem poissonTest_integrable_mixture {L : ℝ} (hL : 0 < L) (k : ℕ)
    (π : Measure ℝ≥0) [IsFiniteMeasure π] : Integrable (fun y : ℝ≥0 => poissonTest L k y) π := by
  apply (integrable_const (μ := π) (1 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold poissonTest
    fun_prop
  · exact Filter.Eventually.of_forall fun y => by
      let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
      have h : (poissonMeasure r).real {k} ≤ 1 := measureReal_le_one
      rw [poissonMeasure_real_singleton] at h
      change ‖poissonTest L k y‖ ≤ 1
      rw [Real.norm_of_nonneg (poissonTest_nonneg_mixture hL k y)]
      exact h

/-- The exact denominator bound for any prior containing the common
heavy-tailed component of mass η. -/
theorem mixedPoissonMass_denominator {π : Measure ℝ≥0} [IsFiniteMeasure π] {η : ℝ≥0}
    (hπ : η • entropyHeavyTail ≤ π) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    4*(η : ℝ)*L * (1+L*(k+1))^(-5 : ℤ) ≤ mixedPoissonMass π L k := by
  have hm : mixedPoissonMass (η • entropyHeavyTail) L k ≤ mixedPoissonMass π L k :=
    integral_mono_measure hπ (Filter.Eventually.of_forall (poissonTest_nonneg_mixture hL k))
      (poissonTest_integrable_mixture hL k π)
  have hint : mixedPoissonMass (η • entropyHeavyTail) L k =
      (η : ℝ) * mixedPoissonMass entropyHeavyTail L k :=
    integral_smul_nnreal_measure _ _
  rw [hint, entropyHeavyTail_mixedPoissonMass_integral hL k] at hm
  calc
    _ = (η : ℝ) * (4*L * (1+L*(k+1))^(-5 : ℤ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (poissonTest_gamma_jensen hL k) (by positivity)) η.coe_nonneg).trans hm

/-- The same denominator bound for the negative witness prior with a
nonnegative residual atom at zero. -/
theorem mixedPoissonMass_negPrior_denominator (σ : SignedMeasure ℝ≥0) (η c : ℝ≥0)
    {L : ℝ} (hL : 0 < L) (k : ℕ) :
    4*(η : ℝ)*L * (1+L*(k+1))^(-5 : ℤ) ≤
      mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart +
        (η • entropyHeavyTail + c • Measure.dirac 0)) L k :=
  mixedPoissonMass_denominator (Measure.le_add_left (Measure.le_add_right le_rfl)) hL k

/-- Pearson chi-square divergence of discrete probability masses. -/
noncomputable def discreteChiSquare {α : Type*} (p q : α → ℝ) : ℝ :=
  ∑' k, (p k - q k)^2 / q k

private theorem mixedPoissonMass_negPrior_denominator_pow (σ : SignedMeasure ℝ≥0)
    (η c : ℝ≥0) (hη : 0 < η) {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    (η : ℝ) / (8 * L^4 * (k+1 : ℝ)^5) ≤
      mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart +
        (η • entropyHeavyTail + c • Measure.dirac 0)) L k := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hη₀ : 0 < (η : ℝ) := hη
  have hkn : 0 < (k+1 : ℝ) := by positivity
  have hpoly : 1+L*(k+1 : ℝ) ≤ 2*L*(k+1 : ℝ) := by
    have h := mul_le_mul hL (show 1 ≤ (k+1 : ℝ) by simp) zero_le_one hL₀.le
    linarith
  calc
    _ = 4*(η : ℝ)*L / (2*L*(k+1 : ℝ))^5 := by field_simp; ring
    _ ≤ 4*(η : ℝ)*L / (1+L*(k+1 : ℝ))^5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hpoly 5)
    _ = 4*(η : ℝ)*L * (1+L*(k+1 : ℝ))^(-5 : ℤ) := by
      rw [div_eq_mul_inv, zpow_neg]
      rfl
    _ ≤ _ := mixedPoissonMass_negPrior_denominator σ η c hL₀ k

/-- The manuscript's chi-square estimate, with the stronger log power 6
from the weighted Laguerre proof. -/
theorem mixedPoissonMass_chiSquare_bound (σ : SignedMeasure ℝ≥0)
    (hSzego : SzegoLaguerreBound) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) (η : ℝ≥0) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ≥0) {L : ℝ}, 1 ≤ L →
      let common := η • entropyHeavyTail + c • Measure.dirac 0
      let p := mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) L
      let q := mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) L
      (∀ k, 0 < q k) ∧ Summable (fun k => (p k - q k)^2 / q k) ∧
        discreteChiSquare p q ≤ D * L^6 * Real.exp (-(L*b)) := by
  have hη₀ : 0 < (η : ℝ) := hη
  let Z := ∑' k : ℕ, 1 / (k+1 : ℝ)^3
  have hs : Summable (fun k : ℕ => 1 / (k+1 : ℝ)^3) := by
    have h := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  obtain ⟨C,hC,hCbound⟩ := mixedPoissonMass_discrepancy_tail σ hSzego hb hbB hgap hH
  have hZ : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  refine ⟨(8*C^2/(η : ℝ))*Z, mul_nonneg (by positivity) hZ, ?_⟩
  intro c L hL common p q
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq (k : ℕ) : 0 < q k :=
    (by positivity : 0 < (η : ℝ)/(8*L^4*(k+1 : ℝ)^5)).trans_le
      (mixedPoissonMass_negPrior_denominator_pow σ η c hη hL k)
  let A := (8*C^2/(η : ℝ)) * L^6 * Real.exp (-(L*b))
  have hpoint (k : ℕ) : (p k - q k)^2 / q k ≤ A * (1 / (k+1 : ℝ)^3) := by
    have hkn : 0 < (k+1 : ℝ) := by positivity
    have hd : |p k - q k| ≤ C*L*Real.exp (-(L*b)/2) / (k+1 : ℝ)^4 := hCbound common hL k
    calc
      _ ≤ (C*L*Real.exp (-(L*b)/2) / (k+1 : ℝ)^4)^2 /
          ((η : ℝ)/(8*L^4*(k+1 : ℝ)^5)) := by
        apply div_le_div₀ (sq_nonneg _) _ (by positivity)
          (mixedPoissonMass_negPrior_denominator_pow σ η c hη hL k)
        rw [← sq_abs (p k - q k)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = _ := by
        have he : Real.exp (-(L*b)/2)^2 = Real.exp (-(L*b)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        unfold A
        simp only [div_pow, mul_pow, he]
        field_simp
  have hsum : Summable (fun k => (p k - q k)^2 / q k) :=
    (hs.mul_left A).of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (hq k).le) hpoint
  refine ⟨hq,hsum,?_⟩
  calc
    _ ≤ ∑' k : ℕ, A * (1 / (k+1 : ℝ)^3) := hsum.tsum_le_tsum hpoint (hs.mul_left A)
    _ = _ := by rw [tsum_mul_left]; unfold A Z; ring

/-- A mixed Poisson count law with a probability prior is normalized. -/
theorem mixedPoissonMass_hasSum (π : Measure ℝ≥0) [IsProbabilityMeasure π] {L : ℝ}
    (hL : 0 < L) : HasSum (mixedPoissonMass π L) 1 := by
  let p := mixedPoissonMass π L
  have hp (k : ℕ) : 0 ≤ p k := integral_nonneg (poissonTest_nonneg_mixture hL k)
  have hi (k : ℕ) : ENNReal.ofReal (p k) =
      ∫⁻ y : ℝ≥0, ENNReal.ofReal (poissonTest L k y) ∂π :=
    ofReal_integral_eq_lintegral_ofReal (poissonTest_integrable_mixture hL k π)
      (Filter.Eventually.of_forall (poissonTest_nonneg_mixture hL k))
  have hnorm : (∑' k : ℕ, ENNReal.ofReal (p k)) = 1 := by
    simp_rw [hi]
    rw [← lintegral_tsum]
    · have hpts (y : ℝ≥0) : (∑' k : ℕ, ENNReal.ofReal (poissonTest L k y)) = 1 := by
        let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
        have h : HasSum (fun k => poissonTest L k y) 1 := hasSum_one_poissonMeasure r
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => poissonTest_nonneg_mixture hL k y) h.summable,
          h.tsum_eq, ENNReal.ofReal_one]
      simp_rw [hpts]
      simp
    · intro k
      have hT : Continuous (fun y : ℝ≥0 => poissonTest L k y) := by unfold poissonTest; fun_prop
      exact hT.measurable.ennreal_ofReal.aemeasurable
  have hsum := ENNReal.hasSum_toReal (f := fun k => ENNReal.ofReal (p k))
    (by rw [hnorm]; exact ENNReal.one_ne_top)
  have he : (∑' k, (ENNReal.ofReal (p k)).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hnorm, ENNReal.toReal_one]
  rw [he] at hsum
  simpa only [ENNReal.toReal_ofReal (hp _)] using hsum

/-- A finite product of identical discrete probability masses. -/
noncomputable def tensorMass {α : Type*} (p : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ :=
  ∏ i, p (x i)

/-- Total variation of discrete probability masses. -/
noncomputable def discreteMassTV {α : Type*} (p q : α → ℝ) : ℝ :=
  (∑' k, |p k - q k|) / 2

private theorem tensorMass_summable {α : Type*} {p : α → ℝ} (hp : Summable p) (n : ℕ) :
    Summable (tensorMass (n := n) p) ∧ (∑' x : Fin n → α, tensorMass p x) = (∑' y, p y)^n := by
  classical
  induction n with
  | zero =>
    have inst : Unique (Fin 0 → α) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
    have he : tensorMass p = (fun _ : Fin 0 → α => 1) := by funext x; simp [tensorMass]
    rw [he]
    have h : HasSum (fun _ : Fin 0 → α => (1 : ℝ)) 1 :=
      hasSum_single (default : Fin 0 → α) (fun x hx => (hx (Subsingleton.elim _ _)).elim)
    exact ⟨h.summable, by simp⟩
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    have he (x : α × (Fin n → α)) : tensorMass p (e x) = p x.1 * tensorMass p x.2 := by
      rw [tensorMass, Fin.prod_univ_succ]
      simp [e, tensorMass]
    have hmul := summable_mul_of_summable_norm hp.norm ih.1.norm
    refine ⟨e.summable_iff.mp (hmul.congr fun x => (he x).symm), ?_⟩
    calc
      _ = ∑' x : α × (Fin n → α), tensorMass p (e x) := (e.tsum_eq _).symm
      _ = ∑' x : α × (Fin n → α), p x.1 * tensorMass p x.2 := tsum_congr he
      _ = _ := by rw [← tsum_mul_tsum_of_summable_norm hp.norm ih.1.norm, ih.2, pow_succ']

private theorem chiSquare_point_eq {p q : ℝ} (hq : 0 < q) :
    (p-q)^2/q = p^2/q - 2*p + q := by
  field_simp
  ring

private theorem discreteChiSquare_second_moment {α : Type*} {p q : α → ℝ}
    (hqp : ∀ k, 0 < q k) (hp : HasSum p 1) (hq : HasSum q 1)
    (hs : Summable fun k => (p k-q k)^2 / q k) :
    Summable (fun k => p k^2 / q k) ∧
      (∑' k, p k^2 / q k) = 1 + discreteChiSquare p q := by
  have he (k : α) : p k^2 / q k = (p k-q k)^2 / q k + 2*p k - q k := by
    rw [chiSquare_point_eq (hqp k)]
    ring
  have hsp := hp.summable.mul_left 2
  refine ⟨((hs.add hsp).sub hq.summable).congr (fun k => (he k).symm), ?_⟩
  simp_rw [he]
  rw [Summable.tsum_sub (hs.add hsp) hq.summable, Summable.tsum_add hs hsp,
    tsum_mul_left, hp.tsum_eq, hq.tsum_eq, discreteChiSquare]
  ring

/-- Exact chi-square tensorization for positive reference masses on a
countable alphabet, with summability of the product divergence. -/
theorem discreteChiSquare_tensor {α : Type*} {p q : α → ℝ}
    (hqp : ∀ k, 0 < q k) (hp : HasSum p 1) (hq : HasSum q 1)
    (hs : Summable fun k => (p k-q k)^2 / q k) (n : ℕ) :
    Summable (fun x : Fin n → α => (tensorMass p x - tensorMass q x)^2 / tensorMass q x) ∧
      discreteChiSquare (tensorMass (n := n) p) (tensorMass q) =
        (1 + discreteChiSquare p q)^n - 1 := by
  have hp' := tensorMass_summable hp.summable n
  have hq' := tensorMass_summable hq.summable n
  have hp'₁ : (∑' x : Fin n → α, tensorMass p x) = 1 := by rw [hp'.2, hp.tsum_eq, one_pow]
  have hq'₁ : (∑' x : Fin n → α, tensorMass q x) = 1 := by rw [hq'.2, hq.tsum_eq, one_pow]
  have hpos (x : Fin n → α) : 0 < tensorMass q x := Finset.prod_pos (fun i _ => hqp (x i))
  have hr := discreteChiSquare_second_moment hqp hp hq hs
  have hr' := tensorMass_summable hr.1 n
  have he (x : Fin n → α) : (tensorMass p x - tensorMass q x)^2 / tensorMass q x =
      tensorMass (fun k => p k^2 / q k) x - 2*tensorMass p x + tensorMass q x := by
    rw [chiSquare_point_eq (hpos x)]
    unfold tensorMass
    rw [Finset.prod_div_distrib, Finset.prod_pow]
  have hsp := hp'.1.mul_left 2
  refine ⟨((hr'.1.sub hsp).add hq'.1).congr (fun x => (he x).symm), ?_⟩
  unfold discreteChiSquare
  have hsum := hr'.2
  rw [hr.2] at hsum
  simp_rw [he]
  rw [Summable.tsum_add (hr'.1.sub hsp) hq'.1, Summable.tsum_sub hr'.1 hsp, tsum_mul_left,
    hp'₁, hq'₁, hsum]
  unfold discreteChiSquare
  ring

/-- The manuscript's Cauchy–Schwarz inequality for discrete probability laws. -/
theorem four_discreteMassTV_sq_le_chiSquare {α : Type*} {p q : α → ℝ}
    (hqp : ∀ k, 0 < q k) (hq : HasSum q 1)
    (hs : Summable fun k => (p k-q k)^2 / q k) :
    4 * discreteMassTV p q ^ 2 ≤ discreteChiSquare p q := by
  let f (k : α) := Real.sqrt (q k)
  let g (k : α) := Real.sqrt ((p k-q k)^2 / q k)
  have hnn (k : α) : 0 ≤ (p k-q k)^2 / q k := div_nonneg (sq_nonneg _) (hqp k).le
  have he (k : α) : f k * g k = |p k-q k| := by
    change Real.sqrt (q k) * Real.sqrt ((p k-q k)^2 / q k) = _
    rw [← Real.sqrt_mul (hqp k).le, mul_div_cancel₀ _ (hqp k).ne', Real.sqrt_sq_eq_abs]
  have hχ : 0 ≤ discreteChiSquare p q := tsum_nonneg hnn
  have habs : 0 ≤ ∑' k, |p k - q k| := tsum_nonneg fun _ => abs_nonneg _
  have hsum : (∑' k, |p k - q k|) ≤ Real.sqrt (discreteChiSquare p q) := by
    apply Real.tsum_le_of_sum_le (fun k => abs_nonneg (p k-q k))
    intro s
    calc
      _ = ∑ k ∈ s, f k * g k := Finset.sum_congr rfl fun k _ => (he k).symm
      _ ≤ Real.sqrt (∑ k ∈ s, (f k)^2) * Real.sqrt (∑ k ∈ s, (g k)^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s f g
      _ ≤ Real.sqrt 1 * Real.sqrt (discreteChiSquare p q) := by
        have hf' : (∑ k ∈ s, (f k)^2) = ∑ k ∈ s, q k :=
          Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hqp k).le)
        have hg' : (∑ k ∈ s, (g k)^2) = ∑ k ∈ s, (p k-q k)^2 / q k :=
          Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hnn k))
        rw [hf', hg']
        gcongr
        · exact (hq.summable.sum_le_tsum _ (fun k _ => (hqp k).le)).trans_eq hq.tsum_eq
        · exact hs.sum_le_tsum _ (fun k _ => hnn k)
      _ = _ := by simp
  have hsq := pow_le_pow_left₀ habs hsum 2
  rw [Real.sq_sqrt hχ] at hsq
  convert hsq using 1
  unfold discreteMassTV
  ring

/-- The chi-square bound in its logarithmic asymptotic form, including the
small-o estimate used for tensorization. -/
theorem mixedPoissonMass_chiSquare_asymptotic (σ : SignedMeasure ℝ≥0)
    (hSzego : SzegoLaguerreBound) {b B : ℝ} (hb : 1 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) (η c : ℝ≥0) (hη : 0 < η) :
    let common := η • entropyHeavyTail + c • Measure.dirac 0
    let χ (S : ℝ) := discreteChiSquare
      (mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) (Real.log S))
      (mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) (Real.log S))
    (χ =O[atTop] fun S => (Real.log S)^14 * S^(-b)) ∧ (χ =o[atTop] fun S => S⁻¹) := by
  intro common χ
  obtain ⟨D,hD,hbound⟩ := mixedPoissonMass_chiSquare_bound σ hSzego (zero_lt_one.trans hb) hbB
    hgap hH η hη
  have hbound' : ∀ᶠ S : ℝ in atTop, ‖χ S‖ ≤ D * ((Real.log S)^6 * S^(-b)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
      with S hL hS
    have h := hbound c hL
    have hnon : 0 ≤ χ S := tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (h.1 k).le)
    rw [Real.norm_of_nonneg hnon, Real.rpow_def_of_pos hS, ← mul_assoc, mul_neg]
    exact h.2.2
  have hbig6 : χ =O[atTop] fun S => (Real.log S)^6 * S^(-b) :=
    Asymptotics.isBigO_iff.mpr ⟨D, hbound'.mono (fun S h => h.trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hD))⟩
  constructor
  · apply hbig6.trans
    apply Asymptotics.IsBigO.of_norm_eventuallyLE
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
      with S hL hS
    rw [Real.norm_of_nonneg (show 0 ≤ (Real.log S)^6 * S^(-b) by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) (by positivity)
  · have ho : (fun S : ℝ => (Real.log S)^6) =o[atTop] (fun S => S^(b-1)) := by
      simpa only [Real.rpow_ofNat] using
        isLittleO_log_rpow_rpow_atTop (s := b-1) (6 : ℝ) (sub_pos.mpr hb)
    have h := ho.mul_isBigO (Asymptotics.isBigO_refl (fun S : ℝ => S^(-b)) atTop)
    have he : (fun S : ℝ => S^(b-1) * S^(-b)) =ᶠ[atTop] fun S => S⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      rw [← Real.rpow_add hS, show b - 1 + -b = (-1 : ℝ) by ring, Real.rpow_neg_one]
    exact hbig6.trans_isLittleO (h.congr' Filter.EventuallyEq.rfl he)

set_option maxHeartbeats 700000 in
/-- The product total variation tends to zero for the actual mixed Poisson
priors in Lemma 7. The two priors are probability measures. -/
theorem mixedPoissonMass_product_tv_tendsto (σ : SignedMeasure ℝ≥0)
    (hSzego : SzegoLaguerreBound) {b B : ℝ} (hb : 1 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) (η c : ℝ≥0) (hη : 0 < η) :
    let common := η • entropyHeavyTail + c • Measure.dirac 0
    let πp := (2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common
    let πq := (2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common
    ∀ [IsProbabilityMeasure πp] [IsProbabilityMeasure πq],
      Tendsto (fun S : ℕ => discreteMassTV
        (tensorMass (n := S-1) (mixedPoissonMass πp (Real.log S)))
        (tensorMass (mixedPoissonMass πq (Real.log S)))) atTop (𝓝 0) := by
  intro common πp πq hp hq
  let p (S : ℝ) := mixedPoissonMass πp (Real.log S)
  let q (S : ℝ) := mixedPoissonMass πq (Real.log S)
  let χ (S : ℝ) := discreteChiSquare (p S) (q S)
  have hχ := (mixedPoissonMass_chiSquare_asymptotic σ hSzego hb hbB hgap hH η c hη).2
  have hχ' : χ =o[atTop] (fun S : ℝ => S⁻¹) := hχ
  have hr : Tendsto (fun S : ℕ => (S : ℝ) * χ S) atTop (𝓝 0) := by
    have h := hχ'.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, div_inv_eq_mul, mul_comm] using h
  have hExp : Tendsto (fun S : ℕ => Real.sqrt ((Real.exp ((S : ℝ) * χ S) - 1) / 4))
      atTop (𝓝 0) := by
    have h : Tendsto (fun S : ℕ => (Real.exp ((S : ℝ) * χ S) - 1) / 4) atTop (𝓝 0) := by
      simpa only [Real.exp_zero, sub_self, zero_div, Function.comp_def] using
        ((Real.continuous_exp.continuousAt.tendsto.comp hr).sub_const 1).div_const 4
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h)
  let tv (S : ℕ) := discreteMassTV (tensorMass (n := S-1) (p S)) (tensorMass (q S))
  change Tendsto tv atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    (Filter.Eventually.of_forall fun _ => div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by positivity)) ?_
  obtain ⟨D,hD,hbound⟩ := mixedPoissonMass_chiSquare_bound σ hSzego (zero_lt_one.trans hb) hbB
    hgap hH η hη
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with S hL
  let L := Real.log S
  have hL' : 1 ≤ L := hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL'
  have hs := hbound c hL'
  have hp₁ : HasSum (p S) 1 := mixedPoissonMass_hasSum πp hL₀
  have hq₁ : HasSum (q S) 1 := mixedPoissonMass_hasSum πq hL₀
  have htensor := discreteChiSquare_tensor hs.1 hp₁ hq₁ hs.2.1 (S-1)
  have hqpos (x : Fin (S-1) → ℕ) : 0 < tensorMass (q S) x := Finset.prod_pos fun i _ => hs.1 _
  have hqTensor : HasSum (tensorMass (n := S-1) (q S)) 1 := by
    have h := tensorMass_summable hq₁.summable (S-1)
    have e : (∑' x : Fin (S-1) → ℕ, tensorMass (q S) x) = 1 := by rw [h.2, hq₁.tsum_eq, one_pow]
    exact e ▸ h.1.hasSum
  have ht := four_discreteMassTV_sq_le_chiSquare hqpos hqTensor htensor.1
  rw [htensor.2] at ht
  have hnon : 0 ≤ χ S := tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (hs.1 k).le)
  have hcast : ((S-1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.sub_le S 1
  have hpow : (1 + χ S)^(S-1) ≤ Real.exp ((S : ℝ) * χ S) := by
    calc
      _ ≤ (Real.exp (χ S))^(S-1) := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (χ S)]) _
      _ = Real.exp (((S-1 : ℕ) : ℝ) * χ S) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcast hnon)
  apply Real.le_sqrt_of_sq_le
  change tv S ^ 2 ≤ (Real.exp ((S : ℝ) * χ S) - 1) / 4
  change 4 * tv S ^ 2 ≤ (1 + χ S)^(S-1) - 1 at ht
  linarith

/-- The equal Jordan masses and the residual atom make the manuscript's
priors probability measures. -/
theorem entropyWitnessPriors_probability (σ : SignedMeasure ℝ≥0)
    (hzero : poissonWitnessTransform σ 0 = 0) (η : ℝ≥0)
    (hη : σ.totalVariation.real univ + (η : ℝ) ≤ 1) :
    let c := (1 - σ.totalVariation.real univ - (η : ℝ)).toNNReal
    let common := η • entropyHeavyTail + c • Measure.dirac 0
    IsProbabilityMeasure ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) ∧
      IsProbabilityMeasure ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) := by
  intro c common
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  have hJ (y : ℝ) : poissonBesselKernel 0 y = 1 := by
    simp [poissonBesselKernel, Real.pi_ne_zero]
  have hmass : μ.real univ = ν.real univ := by
    apply sub_eq_zero.mp
    simpa only [poissonWitnessTransform, hJ, integral_const, smul_eq_mul, mul_one, μ, ν]
      using hzero
  have hm : σ.totalVariation.real univ = μ.real univ + ν.real univ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  have hsmul (a : ℝ≥0) (ξ : Measure ℝ≥0) :
      (a • ξ).real univ = (a : ℝ) * ξ.real univ := by
    change ((((a : ℝ≥0∞) • ξ) univ).toReal) = _
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rfl
  have hc : (c : ℝ) = 1 - σ.totalVariation.real univ - (η : ℝ) :=
    Real.coe_toNNReal _ (by linarith)
  have hcommon : common.real univ = (η : ℝ) + (c : ℝ) := by
    change (η • entropyHeavyTail + c • Measure.dirac 0).real univ = _
    rw [measureReal_add_apply, hsmul, hsmul, probReal_univ, probReal_univ, mul_one, mul_one]
  have hprob (ξ : Measure ℝ≥0) [IsFiniteMeasure ξ]
      (hξ : 2*ξ.real univ = σ.totalVariation.real univ) :
      IsProbabilityMeasure ((2 : ℝ≥0) • ξ + common) := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [measureReal_add_apply, hsmul, hcommon, hc]
    push_cast
    linarith
  exact ⟨hprob μ (by linarith), hprob ν (by linarith)⟩

/-- The product-TV conclusion of Lemma 7 with the precise residual atom
and with both probability-prior instances inferred from the witness budget. -/
theorem entropyWitnessPriors_product_tv_tendsto (σ : SignedMeasure ℝ≥0)
    (hSzego : SzegoLaguerreBound) {b B : ℝ} (hb : 1 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0)
    (hH : ContDiff ℝ ∞ (poissonWitnessTransform σ)) (η : ℝ≥0) (hη : 0 < η)
    (hbudget : σ.totalVariation.real univ + (η : ℝ) ≤ 1) :
    let c := (1 - σ.totalVariation.real univ - (η : ℝ)).toNNReal
    let common := η • entropyHeavyTail + c • Measure.dirac 0
    let πp := (2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common
    let πq := (2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common
    Tendsto (fun S : ℕ => discreteMassTV
      (tensorMass (n := S-1) (mixedPoissonMass πp (Real.log S)))
      (tensorMass (mixedPoissonMass πq (Real.log S)))) atTop (𝓝 0) := by
  have hzero : poissonWitnessTransform σ 0 = 0 :=
    hgap 0 (fun h => lt_irrefl _ ((zero_lt_one.trans hb).trans_le (mem_Icc.mp h).1))
  have hprob := entropyWitnessPriors_probability σ hzero η hbudget
  exact @mixedPoissonMass_product_tv_tendsto σ hSzego b B hb hbB hgap hH η _ hη hprob.1 hprob.2

run_cmd do
  for declaration in #[``ordinaryLaguerre_ode, ``laguerreWeightedOperator,
      ``laguerreWeightedOperator_eigenfunction, ``laguerrePairing, ``laguerreWeightedOperator_adjoint,
      ``laguerrePairing_iterate_eigenfunction, ``mixedPoissonMass_discrepancy_tail,
      ``mixedPoissonMass_discrepancy_tail_log, ``poissonTest_gamma_jensen, ``entropyHeavyTail,
      ``mixedPoissonMass_denominator, ``mixedPoissonMass_negPrior_denominator, ``discreteChiSquare,
      ``mixedPoissonMass_chiSquare_bound, ``mixedPoissonMass_hasSum, ``tensorMass,
      ``discreteMassTV, ``discreteChiSquare_tensor, ``four_discreteMassTV_sq_le_chiSquare,
      ``mixedPoissonMass_chiSquare_asymptotic, ``mixedPoissonMass_product_tv_tendsto,
      ``entropyWitnessPriors_probability, ``entropyWitnessPriors_product_tv_tendsto] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
