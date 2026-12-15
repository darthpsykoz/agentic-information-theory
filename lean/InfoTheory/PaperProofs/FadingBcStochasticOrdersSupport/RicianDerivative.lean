import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BesselShifts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A direct proof of the Rician convex-order comparison. For fixed mean m,
the derivative of the gain density in K is −K/m times the second spatial
derivative of a nonnegative function with a double zero at the origin. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Set Filter MeasureTheory
open scoped Topology

def ricG (K r x : ℝ) := Real.exp (-K-r*x) * (x^2 * besselShift 2 (K*r*x))
def ricG₁ (K r x : ℝ) := Real.exp (-K-r*x) *
  (x * besselShift 1 (K*r*x) - r*x^2 * besselShift 2 (K*r*x))
def ricG₂ (K r x : ℝ) := Real.exp (-K-r*x) *
  (besselShift 0 (K*r*x) - 2*r*x*besselShift 1 (K*r*x) + r^2*x^2*besselShift 2 (K*r*x))

theorem scaled_shift_deriv (k : ℕ) (a x : ℝ) :
    HasDerivAt (fun y => y^(k+1) * besselShift (k+1) (a*y))
      (x^k * besselShift k (a*x)) x := by
  have hd := (shift_deriv (k+1) (a*x)).comp x ((hasDerivAt_id' x).const_mul a)
  convert! (hasDerivAt_pow (k+1) x).mul hd using 1
  rw [shift_recurrence k (a*x),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Function.comp_apply]
  ring

theorem ricG_deriv (K r x : ℝ) : HasDerivAt (ricG K r) (ricG₁ K r x) x := by
  have hd := (((hasDerivAt_id' x).const_mul r).const_sub (-K)).exp
  convert! hd.mul (scaled_shift_deriv 1 (K*r) x) using 1
  unfold ricG₁
  ring

theorem ricG₁_deriv (K r x : ℝ) : HasDerivAt (ricG₁ K r) (ricG₂ K r x) x := by
  have hd := (((hasDerivAt_id' x).const_mul r).const_sub (-K)).exp
  have h₀ := scaled_shift_deriv 0 (K*r) x
  have h₁ := scaled_shift_deriv 1 (K*r) x
  have hh := hd.mul (h₀.sub (h₁.const_mul r))
  convert hh using 1
  · funext y
    simp [ricG₁,mul_assoc]
  · simp only [ricG₂,Pi.sub_apply]
    ring

theorem rician_parameter_deriv (K m x : ℝ) :
    HasDerivAt (fun k => ricianDensity k ((k+1)/m) x)
      ((-K/m) * ricG₂ K ((K+1)/m) x) K := by
  have hK := hasDerivAt_id' K
  have hr := (hK.add_const 1).div_const m
  have he := (hK.neg.sub (hr.mul_const x)).exp
  have hb := (shift_deriv 0 (K*((K+1)/m)*x)).comp K ((hK.mul hr).mul_const x)
  unfold ricianDensity
  rw [← shift_zero]
  convert! (hr.mul he).mul hb using 1
  simp only [ricG₂,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Function.comp_apply]
  have hh := shift_recurrence 0 (K*((K+1)/m)*x)
  simp only [Nat.cast_zero,zero_add,one_mul] at hh
  rw [hh]
  simp only [div_eq_mul_inv]
  ring

theorem rician_primitive (K r t x : ℝ) :
    HasDerivAt (fun y => (t-y)*ricG₁ K r y + ricG K r y) ((t-x)*ricG₂ K r x) x := by
  convert (((hasDerivAt_id' x).const_sub t).mul (ricG₁_deriv K r x)).add
    (ricG_deriv K r x) using 1
  ring


def ricShortfall (m t K : ℝ) :=
  ∫ x in (0:ℝ)..t, (t-x)*ricianDensity K ((K+1)/m) x

set_option maxHeartbeats 600000 in
theorem rician_shortfall_deriv (K m t : ℝ) :
    HasDerivAt (ricShortfall m t) ((-K/m)*ricG K ((K+1)/m) t) K := by
  let F := fun k x : ℝ => (t-x)*ricianDensity k ((k+1)/m) x
  let D := fun k x : ℝ => (t-x)*((-k/m)*ricG₂ k ((k+1)/m) x)
  have hc (k : ℝ) : Continuous (F k) :=
    (continuous_const.sub continuous_id).mul (continuous_ricianDensity _ _)
  have hd : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by
    unfold D ricG₂
    fun_prop
  have hd' : Continuous (D K) := by unfold D ricG₂; fun_prop
  let S := Icc (K-1) (K+1)
  have hs : S ∈ 𝓝 K := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M,hM⟩ := ((show IsCompact S from isCompact_Icc).prod
    (isCompact_uIcc (a := 0) (b := t))).exists_bound_of_continuousOn hd.continuousOn
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := t) (bound := fun _ => M)
    hs (Eventually.of_forall fun k => (hc k).aestronglyMeasurable)
    ((hc K).intervalIntegrable _ _) hd'.aestronglyMeasurable
    (Eventually.of_forall fun x hx k hk => hM (k,x) ⟨hk,uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ k _ => (rician_parameter_deriv k m x).const_mul (t-x))
  have he : (∫ x in (0:ℝ)..t, D K x) = (-K/m)*ricG K ((K+1)/m) t := by
    let r := (K+1)/m
    have hG : Continuous (fun x => (t-x)*ricG₂ K r x) := by unfold ricG₂; fun_prop
    have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => rician_primitive K r t x) (hG.intervalIntegrable (0:ℝ) t)
    have hid : D K = fun x => (-K/m)*((t-x)*ricG₂ K r x) := by
      funext x
      exact mul_left_comm _ _ _
    rw [hid,intervalIntegral.integral_const_mul,hprim]
    simp [ricG,ricG₁,r]
  rw [← he]
  exact hh.2

theorem rician_shortfall_antitone {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    AntitoneOn (ricShortfall m t) (Ici 0) := by
  have hd : Differentiable ℝ (ricShortfall m t) :=
    fun k => (rician_shortfall_deriv k m t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn ?_
  intro k hk
  have hk' : 0 ≤ k := interior_subset hk
  rw [(rician_shortfall_deriv k m t).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (shift_nonneg _ (by positivity)))


run_cmd do
  for result in #[``scaled_shift_deriv, ``ricG_deriv, ``ricG₁_deriv, ``rician_parameter_deriv, ``rician_primitive, ``rician_shortfall_deriv, ``rician_shortfall_antitone] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
