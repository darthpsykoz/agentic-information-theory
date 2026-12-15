import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerrePoisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic

/-! Exact uniform bounds used in rational quadrature of the Bessel entropy target. -/

open Filter MeasureTheory Real Set
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem cosine_abs_sub_le_sq_abs_sub (u v : ℝ) :
    |cos u-cos v| ≤ |u^2-v^2|/2 := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
  calc
    _ ≤ 2*(|(u+v)/2| * |(u-v)/2|) := by
      rw [neg_neg,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (abs_sin_le_abs (x := (u+v)/2)) (abs_sin_le_abs (x := (u-v)/2))
        (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    _ = (|u+v| * |u-v|)/2 := by
      simp only [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ = _ := by rw [← abs_mul, show (u+v)*(u-v) = u^2-v^2 by ring]

/-- The exact modulus in the product parameter for the manuscript's angular Bessel kernel. -/
theorem angularBesselKernel_product_lipschitz {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    |(∫ θ in (0 : ℝ)..(2*π), cos (2*Real.sqrt z*cos θ))/(2*π) -
      (∫ θ in (0 : ℝ)..(2*π), cos (2*Real.sqrt w*cos θ))/(2*π)| ≤ |z-w| := by
  let f (θ : ℝ) := cos (2*Real.sqrt z*cos θ)
  let g (θ : ℝ) := cos (2*Real.sqrt w*cos θ)
  have hp : 0 < 2*π := by positivity
  have hf : IntervalIntegrable f volume 0 (2*π) :=
    (by unfold f; fun_prop : Continuous f).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume 0 (2*π) :=
    (by unfold g; fun_prop : Continuous g).intervalIntegrable _ _
  have hpt (θ : ℝ) : |f θ-g θ| ≤ 2*|z-w| * (cos θ)^2 := by
    have h := cosine_abs_sub_le_sq_abs_sub (2*Real.sqrt z*cos θ) (2*Real.sqrt w*cos θ)
    have he : (2*Real.sqrt z*cos θ)^2-(2*Real.sqrt w*cos θ)^2 =
      (4*(cos θ)^2)*(z-w) := by
      rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hz,Real.sq_sqrt hw]
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(cos θ)^2)] at h
    unfold f g
    linarith only [h]
  change |(∫ θ in (0 : ℝ)..(2*π), f θ)/(2*π) -
    (∫ θ in (0 : ℝ)..(2*π), g θ)/(2*π)| ≤ |z-w|
  rw [← sub_div, abs_div, abs_of_pos hp, ← intervalIntegral.integral_sub hf hg]
  apply (div_le_iff₀ hp).2
  have hbound : (∫ θ in (0 : ℝ)..(2*π), |f θ-g θ|) ≤
      ∫ θ in (0 : ℝ)..(2*π), 2*|z-w| * (cos θ)^2 := by
    apply intervalIntegral.integral_mono_on hp.le (hf.sub hg).abs
    · have hc : Continuous (fun θ : ℝ => 2*|z-w| * (cos θ)^2) := by fun_prop
      exact hc.intervalIntegrable _ _
    · exact fun θ _ => hpt θ
  have hcos : (∫ θ in (0 : ℝ)..(2*π), cos θ^2) = π := by
    rw [integral_cos_sq]
    simp [Real.sin_two_pi]
  rw [intervalIntegral.integral_const_mul, hcos] at hbound
  have hi := intervalIntegral.norm_integral_le_integral_norm (f := fun θ => f θ-g θ) (μ := volume) hp.le
  simp only [Real.norm_eq_abs] at hi
  exact (hi.trans hbound).trans_eq (by ring)

/-- Positive rational dilations approximate the real dilation uniformly on the full half-line,
using the Lipschitz estimate on compact sets and the shared tail. -/
theorem exists_rational_dilation_uniform (f : ℝ → ℝ)
    (hLip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |f x-f y| ≤ |x-y|)
    (hzero : Tendsto f atTop (𝓝 0))
    {t ε : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hε : 0 < ε) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ ∀ y : ℝ, 0 ≤ y →
      |f ((q : ℝ)*y)-f (t*y)| ≤ ε/2 := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 hzero) (ε/4) (by linarith))
  let Y := max 1 (2*A/t)
  have hY : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  let δ := min (t/2) (ε/(2*Y))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hlow : max 0 (t-δ) < t := max_lt ht (by linarith)
  have hhi : t < min 1 (t+δ) := lt_min ht₁ (by linarith)
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (hlow.trans hhi)
  have hqpos : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hq₀
  have hql : t-δ < (q : ℝ) := (le_max_right _ _).trans_lt hq₀
  have hqu : (q : ℝ) < t+δ := hq₁.trans_le (min_le_right _ _)
  have hdist : |(q : ℝ)-t| ≤ δ := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hqhalf : t/2 ≤ (q : ℝ) := by linarith [show δ ≤ t/2 from min_le_left _ _]
  refine ⟨q,hqpos,hq₁.trans_le (min_le_left _ _),?_⟩
  intro y hy
  by_cases h : y ≤ Y
  · have h := calc
      |f ((q : ℝ)*y)-f (t*y)| ≤ |(q : ℝ)*y-t*y| :=
        hLip _ _ (mul_nonneg hqpos.le hy) (mul_nonneg ht.le hy)
      _ = |(q : ℝ)-t| * y := by rw [← sub_mul,abs_mul,abs_of_nonneg hy]
      _ ≤ δ*Y := mul_le_mul hdist h hy hδ.le
      _ ≤ (ε/(2*Y))*Y := mul_le_mul_of_nonneg_right (min_le_right _ _) hY.le
      _ = ε/2 := by field_simp
    exact h
  · have hAy : A ≤ (t/2)*y := by
      have H := (div_le_iff₀ ht).1 ((le_max_right (1 : ℝ) (2*A/t)).trans (not_le.mp h).le)
      linarith
    have hqA := hAy.trans (mul_le_mul_of_nonneg_right hqhalf hy)
    have htA := hAy.trans (mul_le_mul_of_nonneg_right (show t/2 ≤ t by linarith) hy)
    have hq := hA _ hqA
    have ht' := hA _ htA
    rw [Real.dist_eq, sub_zero] at hq ht'
    exact (abs_sub _ _).trans (by linarith)

/-- The closure of a rational span is a real subspace, hence contains the real span
of every set it already contains. -/
theorem real_span_subset_rat_span_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ E]
    [IsScalarTower ℚ ℝ E] [ContinuousConstSMul ℚ E]
    {S T : Set E} (hST : S ⊆ closure ((Submodule.span ℚ T : Submodule ℚ E) : Set E)) :
    (Submodule.span ℝ S : Set E) ⊆ closure ((Submodule.span ℚ T : Submodule ℚ E) : Set E) := by
  let Q := (Submodule.span ℚ T).topologicalClosure
  have hsmul (a : ℝ) (x : E) (hx : x ∈ Q) : a • x ∈ Q := by
    have hcont : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    have hQclosed : IsClosed (Q : Set E) := (Submodule.span ℚ T).isClosed_topologicalClosure
    have hclosed : IsClosed {r : ℝ | r • x ∈ Q} := hQclosed.preimage hcont
    have hrat : range (fun q : ℚ => (q : ℝ)) ⊆ {r : ℝ | r • x ∈ Q} := by
      rintro _ ⟨q,rfl⟩
      change (q : ℝ) • x ∈ Q
      rw [show (q : ℝ) • x = q • x from IsScalarTower.algebraMap_smul ℝ q x]
      exact Q.smul_mem q hx
    exact closure_minimal hrat hclosed (Rat.denseRange_cast a)
  let R : Submodule ℝ E :=
    { carrier := Q
      zero_mem' := Q.zero_mem
      add_mem' := fun hx hy => Q.add_mem hx hy
      smul_mem' := hsmul }
  exact Submodule.span_le.2 (show S ⊆ R from hST)

/-- The rational partial sum used to evaluate a kernel at rational product `t*y`. -/
def besselRationalPartial (z : ℚ) (M : ℕ) : ℚ :=
  ∑ j ∈ Finset.range M, (-z)^j / (j.factorial : ℚ)^2

/-- The rational geometric remainder certificate after the first `M` terms. -/
def besselRationalRemainder (z : ℚ) (M : ℕ) : ℚ :=
  2*z^M/(M.factorial : ℚ)^2

private theorem besselSeries_geometric_domination {z : ℝ} (hz : 0 ≤ z)
    {M : ℕ} (hM : 2*z ≤ ((M : ℝ)+1)^2) (j : ℕ) :
    z^(j+M)/((j+M).factorial : ℝ)^2 ≤
      z^M/(M.factorial : ℝ)^2*(1/2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hM' : 2*z ≤ ((j : ℝ)+(M : ℝ)+1)^2 :=
        hM.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) M])
      have he : z/((j : ℝ)+(M : ℝ)+1)^2 ≤ (1/2 : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < ((j : ℝ)+(M : ℝ)+1)^2)]
        linarith only [hM']
      rw [show j+1+M = j+M+1 by omega, Nat.factorial_succ, pow_succ z, pow_succ (1/2 : ℝ)]
      push_cast
      rw [mul_pow]
      calc
        _ = (z^(j+M)/((j+M).factorial : ℝ)^2) * (z/((j : ℝ)+(M : ℝ)+1)^2) := by
          simp only [div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (z^M/(M.factorial : ℝ)^2*(1/2 : ℝ)^j)*(1/2) :=
          mul_le_mul ih he (by positivity) (by positivity)
        _ = _ := by ring

private theorem besselSeries_real_truncation {z : ℝ} (hz : 0 ≤ z)
    {M : ℕ} (hM : 2*z ≤ ((M : ℝ)+1)^2) :
    |(∑' j, besselSeriesTerm z j)-(∑ j ∈ Finset.range M, besselSeriesTerm z j)| ≤
      2*z^M/(M.factorial : ℝ)^2 := by
  have hs := summable_norm_besselSeriesTerm z
  have hm (j : ℕ) : ‖besselSeriesTerm z (j+M)‖ =
      z^(j+M)/((j+M).factorial : ℝ)^2 := by
    rw [besselSeriesTerm, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hz,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hS : Summable (besselSeriesTerm z) := hs.of_norm
  have htail : Summable (fun j : ℕ => ‖besselSeriesTerm z (j+M)‖) :=
    (summable_nat_add_iff M).2 hs
  have hgeom : Summable (fun j : ℕ => (z^M/(M.factorial : ℝ)^2)*(1/2 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hle (j : ℕ) : ‖besselSeriesTerm z (j+M)‖ ≤ (z^M/(M.factorial : ℝ)^2)*(1/2 : ℝ)^j := by
    rw [hm]
    exact besselSeries_geometric_domination hz hM j
  rw [← hS.sum_add_tsum_nat_add M, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm htail).trans ((htail.tsum_le_tsum hle hgeom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
  norm_num
  ring

/-- The actual real Bessel series is certified by the displayed rational partial sum and remainder. -/
theorem besselSeries_rational_truncation {z : ℚ} (hz : 0 ≤ z)
    {M : ℕ} (hM : 2*z ≤ ((M : ℚ)+1)^2) :
    |(∑' j, besselSeriesTerm (z : ℝ) j)-(besselRationalPartial z M : ℝ)| ≤
      (besselRationalRemainder z M : ℝ) := by
  have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
  have hM' : 2*(z : ℝ) ≤ ((M : ℝ)+1)^2 := by exact_mod_cast hM
  have hS : (besselRationalPartial z M : ℝ) = ∑ j ∈ Finset.range M, besselSeriesTerm (z : ℝ) j := by
    unfold besselRationalPartial besselSeriesTerm
    push_cast
    rfl
  rw [hS]
  unfold besselRationalRemainder
  push_cast
  exact besselSeries_real_truncation hz' hM'

run_cmd do
  for declaration in #[``angularBesselKernel_product_lipschitz, ``exists_rational_dilation_uniform,
      ``real_span_subset_rat_span_closure, ``besselSeries_rational_truncation] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
