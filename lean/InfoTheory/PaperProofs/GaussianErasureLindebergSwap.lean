import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Lindeberg replacement with a Lipschitz second derivative

Infrastructure for a kernel-checked converse for the Gaussian erasure channel.
The December 3 attempt reduces a fixed-`(P, ε)` disproof of the frozen dispersion formula to
a smooth lower approximation of a CDF plus a Lindeberg replacement of independent,
non-identically distributed likelihood summands by variance-matched Gaussian summands.
This file proves the replacement step.

* `taylor2_remainder_le`: if `f'` exists, `f''` exists and `f''` is `K`-Lipschitz, then
  `|f (s + x) - f s - f' s * x - f'' s * x^2 / 2| ≤ K * |x|^3`.
* `lindeberg_swap`: if `X` and `G` are each independent of `S`, have equal means, equal second
  moments and finite third absolute moments, then
  `|E f (S + X) - E f (S + G)| ≤ K * (E|X|^3 + E|G|^3)` for bounded `f, f', f''`.
* `lindeberg_telescope`: for `n` summands `X i` and replacements `G i` such that the family
  of all `2n` variables is independent, the sums satisfy
  `|E f (∑ X i) - E f (∑ G i)| ≤ K * ∑ (E|X i|^3 + E|G i|^3)`.

No identical distribution is assumed, which is the point: the summands of the Gaussian-erasure
information density depend on the codeword symbol `x_i`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianErasureLindebergSwap

/-- Second-order Taylor bound with a Lipschitz second derivative (constant `K`, not `K/6`). -/
theorem taylor2_remainder_le {f f1 f2 : ℝ → ℝ} {K : ℝ}
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hK : ∀ a b, |f2 a - f2 b| ≤ K * |a - b|) (s x : ℝ) :
    |f (s + x) - f s - f1 s * x - f2 s * x ^ 2 / 2| ≤ K * |x| ^ 3 := by
  have hK0 : 0 ≤ K := by
    have h := hK 1 0
    norm_num at h
    exact (abs_nonneg _).trans h
  set U : Set ℝ := uIcc 0 x with hU
  have hUc : Convex ℝ U := convex_uIcc 0 x
  have h0U : (0 : ℝ) ∈ U := left_mem_uIcc
  have hxU : x ∈ U := right_mem_uIcc
  have hle : ∀ u ∈ U, |u| ≤ |x| := by
    intro u hu
    simpa using abs_sub_left_of_mem_uIcc hu
  -- first derivative of the remainder
  let g1 : ℝ → ℝ := fun u => f1 (s + u) - f1 s - f2 s * u
  have hg1 : ∀ u, HasDerivAt g1 (f2 (s + u) - f2 s) u := by
    intro u
    have h1 := (hf1 (s + u)).comp_const_add s u
    have h := (h1.sub_const (f1 s)).sub ((hasDerivAt_id u).const_mul (f2 s))
    convert h using 1
    · funext v; simp [g1]
    · simp
  have hg1b : ∀ u ∈ U, |g1 u| ≤ K * |x| * |x| := by
    intro u hu
    have hb : ∀ v ∈ U, ‖f2 (s + v) - f2 s‖ ≤ K * |x| := by
      intro v hv
      have := hK (s + v) s
      rw [Real.norm_eq_abs]
      calc |f2 (s + v) - f2 s| ≤ K * |s + v - s| := this
        _ = K * |v| := by ring_nf
        _ ≤ K * |x| := mul_le_mul_of_nonneg_left (hle v hv) hK0
    have := hUc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hg1 v).hasDerivWithinAt) hb h0U hu
    have hg10 : g1 0 = 0 := by simp [g1]
    rw [hg10, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
    calc |g1 u| ≤ K * |x| * |u| := this
      _ ≤ K * |x| * |x| := mul_le_mul_of_nonneg_left (hle u hu) (by positivity)
  -- the remainder itself
  let g0 : ℝ → ℝ := fun u => f (s + u) - f s - f1 s * u - f2 s * u ^ 2 / 2
  have hg0 : ∀ u, HasDerivAt g0 (g1 u) u := by
    intro u
    have h1 := (hf (s + u)).comp_const_add s u
    have h2 := (hasDerivAt_id u).const_mul (f1 s)
    have h3 := ((hasDerivAt_pow 2 u).const_mul (f2 s)).div_const 2
    have := ((h1.sub_const (f s)).sub h2).sub h3
    convert this using 1
    · funext v; simp only [g0, Pi.sub_apply, id]
    · simp only [g1]; ring
  have := hUc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hg0 v).hasDerivWithinAt) (fun v hv => by
      rw [Real.norm_eq_abs]; exact hg1b v hv) h0U hxU
  have hg00 : g0 0 = 0 := by simp [g0]
  rw [hg00, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
  calc |f (s + x) - f s - f1 s * x - f2 s * x ^ 2 / 2| = |g0 x| := rfl
    _ ≤ K * |x| * |x| * |x| := this
    _ = K * |x| ^ 3 := by ring

section Swap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Second-order expansion of `E f (S + X)` when `X` is independent of `S`. -/
theorem expand_expectation {f f1 f2 : ℝ → ℝ} {K B0 B1 B2 : ℝ}
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hK : ∀ a b, |f2 a - f2 b| ≤ K * |a - b|)
    (hb0 : ∀ x, |f x| ≤ B0) (hb1 : ∀ x, |f1 x| ≤ B1) (hb2 : ∀ x, |f2 x| ≤ B2)
    {S X : Ω → ℝ} (hS : Measurable S) (hX : Measurable X) (hSX : IndepFun S X μ)
    (hXi : Integrable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hX3 : Integrable (fun ω => |X ω| ^ 3) μ) :
    ∃ r : ℝ, |r| ≤ K * ∫ ω, |X ω| ^ 3 ∂μ ∧
      ∫ ω, f (S ω + X ω) ∂μ =
        (∫ ω, f (S ω) ∂μ) + (∫ ω, f1 (S ω) ∂μ) * (∫ ω, X ω ∂μ) +
          (∫ ω, f2 (S ω) ∂μ) * (∫ ω, X ω ^ 2 ∂μ) / 2 + r := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf1c : Continuous f1 := continuous_iff_continuousAt.2 fun x => (hf1 x).continuousAt
  have hf2c : Continuous f2 := by
    have hK0 : 0 ≤ K := by
      have h := hK 1 0
      norm_num at h
      exact (abs_nonneg _).trans h
    refine Metric.continuous_iff.2 fun b e he => ⟨e / (K + 1), by positivity, fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    calc |f2 a - f2 b| ≤ K * |a - b| := hK a b
      _ ≤ (K + 1) * |a - b| := by nlinarith [abs_nonneg (a - b)]
      _ < (K + 1) * (e / (K + 1)) := by gcongr
      _ = e := by field_simp
  have hA : Integrable (fun ω => f (S ω + X ω)) μ :=
    Integrable.of_bound (hfc.measurable.comp (hS.add hX)).aestronglyMeasurable B0
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
  have hB : Integrable (fun ω => f (S ω)) μ :=
    Integrable.of_bound (hfc.measurable.comp hS).aestronglyMeasurable B0
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
  have hC1 : Integrable (fun ω => f1 (S ω) * X ω) μ :=
    hXi.bdd_mul (hf1c.measurable.comp hS).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb1 _)
  have hC2' : Integrable (fun ω => f2 (S ω) * X ω ^ 2) μ :=
    hX2.bdd_mul (hf2c.measurable.comp hS).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb2 _)
  have hC2 : Integrable (fun ω => f2 (S ω) * X ω ^ 2 / 2) μ := hC2'.div_const 2
  set R : Ω → ℝ := fun ω => f (S ω + X ω) - f (S ω) - f1 (S ω) * X ω - f2 (S ω) * X ω ^ 2 / 2
    with hRdef
  have hR : Integrable R μ := ((hA.sub hB).sub hC1).sub hC2
  have hRb : |∫ ω, R ω ∂μ| ≤ K * ∫ ω, |X ω| ^ 3 ∂μ := by
    rw [← integral_const_mul]
    have := norm_integral_le_of_norm_le (hX3.const_mul K)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact taylor2_remainder_le hf hf1 hK (S ω) (X ω))
    simpa [Real.norm_eq_abs] using this
  -- independence identities
  have hI1 : ∫ ω, f1 (S ω) * X ω ∂μ = (∫ ω, f1 (S ω) ∂μ) * ∫ ω, X ω ∂μ :=
    (hSX.comp hf1c.measurable measurable_id).integral_fun_mul_eq_mul_integral
      (hf1c.measurable.comp hS).aestronglyMeasurable hX.aestronglyMeasurable
  have hI2 : ∫ ω, f2 (S ω) * X ω ^ 2 ∂μ = (∫ ω, f2 (S ω) ∂μ) * ∫ ω, X ω ^ 2 ∂μ :=
    (hSX.comp hf2c.measurable (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      (hf2c.measurable.comp hS).aestronglyMeasurable (hX.pow_const 2).aestronglyMeasurable
  refine ⟨∫ ω, R ω ∂μ, hRb, ?_⟩
  have hsplit : (fun ω => f (S ω + X ω)) =
      fun ω => ((f (S ω) + f1 (S ω) * X ω) + f2 (S ω) * X ω ^ 2 / 2) + R ω := by
    funext ω; simp only [hRdef]; ring
  have hBC1 : Integrable (fun ω => f (S ω) + f1 (S ω) * X ω) μ := hB.add hC1
  have hBC12 : Integrable
      (fun ω => f (S ω) + f1 (S ω) * X ω + f2 (S ω) * X ω ^ 2 / 2) μ := hBC1.add hC2
  rw [hsplit, integral_add hBC12 hR, integral_add hBC1 hC2,
    integral_add hB hC1, integral_div, hI1, hI2]

/-- **Lindeberg swap.** Replacing an independent summand `X` by `G` with the same first two
moments changes `E f (S + ·)` by at most `K (E|X|^3 + E|G|^3)`. -/
theorem lindeberg_swap {f f1 f2 : ℝ → ℝ} {K B0 B1 B2 : ℝ}
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hK : ∀ a b, |f2 a - f2 b| ≤ K * |a - b|)
    (hb0 : ∀ x, |f x| ≤ B0) (hb1 : ∀ x, |f1 x| ≤ B1) (hb2 : ∀ x, |f2 x| ≤ B2)
    {S X G : Ω → ℝ} (hS : Measurable S) (hX : Measurable X) (hG : Measurable G)
    (hSX : IndepFun S X μ) (hSG : IndepFun S G μ)
    (hXi : Integrable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hX3 : Integrable (fun ω => |X ω| ^ 3) μ)
    (hGi : Integrable G μ) (hG2 : Integrable (fun ω => G ω ^ 2) μ)
    (hG3 : Integrable (fun ω => |G ω| ^ 3) μ)
    (hm1 : ∫ ω, X ω ∂μ = ∫ ω, G ω ∂μ) (hm2 : ∫ ω, X ω ^ 2 ∂μ = ∫ ω, G ω ^ 2 ∂μ) :
    |(∫ ω, f (S ω + X ω) ∂μ) - ∫ ω, f (S ω + G ω) ∂μ| ≤
      K * ((∫ ω, |X ω| ^ 3 ∂μ) + ∫ ω, |G ω| ^ 3 ∂μ) := by
  obtain ⟨r, hr, hEX⟩ := expand_expectation hf hf1 hK hb0 hb1 hb2 hS hX hSX hXi hX2 hX3
  obtain ⟨q, hq, hEG⟩ := expand_expectation hf hf1 hK hb0 hb1 hb2 hS hG hSG hGi hG2 hG3
  rw [hEX, hEG, hm1, hm2]
  have : |r - q| ≤ |r| + |q| := abs_sub _ _
  calc _ = |r - q| := by ring_nf
    _ ≤ _ := by nlinarith

/-- **Lindeberg replacement for independent, non-identically distributed summands.**
If the `2n` variables `X 0, …, X (n-1), G 0, …, G (n-1)` are independent and `X i`, `G i` have
equal first and second moments, then replacing every `X i` by `G i` changes `E f (∑ ·)` by at
most `K ∑ (E|X i|^3 + E|G i|^3)`, where `K` is a Lipschitz constant of `f''`. -/
theorem lindeberg_telescope {f f1 f2 : ℝ → ℝ} {K B0 B1 B2 : ℝ}
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hK : ∀ a b, |f2 a - f2 b| ≤ K * |a - b|)
    (hb0 : ∀ x, |f x| ≤ B0) (hb1 : ∀ x, |f1 x| ≤ B1) (hb2 : ∀ x, |f2 x| ≤ B2)
    (X G : ℕ → Ω → ℝ) (n : ℕ)
    (hInd : iIndepFun (Sum.elim X G) μ)
    (hXm : ∀ i, Measurable (X i)) (hGm : ∀ i, Measurable (G i))
    (hXi : ∀ i, Integrable (X i) μ) (hX2 : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hX3 : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ)
    (hGi : ∀ i, Integrable (G i) μ) (hG2 : ∀ i, Integrable (fun ω => G i ω ^ 2) μ)
    (hG3 : ∀ i, Integrable (fun ω => |G i ω| ^ 3) μ)
    (hm1 : ∀ i, ∫ ω, X i ω ∂μ = ∫ ω, G i ω ∂μ)
    (hm2 : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = ∫ ω, G i ω ^ 2 ∂μ) :
    |(∫ ω, f (∑ i ∈ Finset.range n, X i ω) ∂μ) - ∫ ω, f (∑ i ∈ Finset.range n, G i ω) ∂μ| ≤
      K * ∑ i ∈ Finset.range n, ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |G i ω| ^ 3 ∂μ) := by
  classical
  set Y : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim X G with hY
  have hYm : ∀ j, Measurable (Y j) := by
    rintro (i | i)
    · exact hXm i
    · exact hGm i
  -- the index set of all summands other than the `k`-th
  let T : ℕ → Finset (ℕ ⊕ ℕ) := fun k => (Finset.Ico (k + 1) n).disjSum (Finset.range k)
  let S : ℕ → Ω → ℝ := fun k => ∑ j ∈ T k, Y j
  have hS_apply : ∀ k ω, S k ω =
      (∑ i ∈ Finset.Ico (k + 1) n, X i ω) + ∑ i ∈ Finset.range k, G i ω := by
    intro k ω
    simp only [S, T, Finset.sum_disjSum, hY, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Finset.sum_apply]
  have hSm : ∀ k, Measurable (S k) := fun k => by
    have e : S k = fun ω => ∑ j ∈ T k, Y j ω := by
      funext ω; simp only [S, Finset.sum_apply]
    rw [e]
    exact Finset.measurable_sum _ fun j _ => hYm j
  have hSX : ∀ k, IndepFun (S k) (X k) μ := by
    intro k
    have h := hInd.indepFun_finsetSum_of_notMem hYm (s := T k) (i := Sum.inl k)
      (by simp [T])
    simpa [S, hY] using h
  have hSG : ∀ k, IndepFun (S k) (G k) μ := by
    intro k
    have h := hInd.indepFun_finsetSum_of_notMem hYm (s := T k) (i := Sum.inr k)
      (by simp [T])
    simpa [S, hY] using h
  -- hybrid sums
  let H : ℕ → Ω → ℝ := fun k ω =>
    (∑ i ∈ Finset.Ico k n, X i ω) + ∑ i ∈ Finset.range k, G i ω
  let E : ℕ → ℝ := fun k => ∫ ω, f (H k ω) ∂μ
  have hHX : ∀ k < n, ∀ ω, H k ω = S k ω + X k ω := by
    intro k hk ω
    rw [hS_apply]
    simp only [H]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    ring
  have hHG : ∀ k, ∀ ω, H (k + 1) ω = S k ω + G k ω := by
    intro k ω
    rw [hS_apply]
    simp only [H]
    rw [Finset.sum_range_succ]
    ring
  have hH0 : ∀ ω, H 0 ω = ∑ i ∈ Finset.range n, X i ω := by
    intro ω; simp [H]
  have hHn : ∀ ω, H n ω = ∑ i ∈ Finset.range n, G i ω := by
    intro ω; simp [H]
  have hstep : ∀ k ∈ Finset.range n, |E k - E (k + 1)| ≤
      K * ((∫ ω, |X k ω| ^ 3 ∂μ) + ∫ ω, |G k ω| ^ 3 ∂μ) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    have e1 : E k = ∫ ω, f (S k ω + X k ω) ∂μ := by
      simp only [E]; congr 1; funext ω; rw [hHX k hk' ω]
    have e2 : E (k + 1) = ∫ ω, f (S k ω + G k ω) ∂μ := by
      simp only [E]; congr 1; funext ω; rw [hHG k ω]
    rw [e1, e2]
    exact lindeberg_swap hf hf1 hK hb0 hb1 hb2 (hSm k) (hXm k) (hGm k) (hSX k) (hSG k)
      (hXi k) (hX2 k) (hX3 k) (hGi k) (hG2 k) (hG3 k) (hm1 k) (hm2 k)
  have htel : E 0 - E n = ∑ k ∈ Finset.range n, (E k - E (k + 1)) :=
    (Finset.sum_range_sub' E n).symm
  have hE0 : E 0 = ∫ ω, f (∑ i ∈ Finset.range n, X i ω) ∂μ := by
    simp only [E]; congr 1; funext ω; rw [hH0 ω]
  have hEn : E n = ∫ ω, f (∑ i ∈ Finset.range n, G i ω) ∂μ := by
    simp only [E]; congr 1; funext ω; rw [hHn ω]
  rw [← hE0, ← hEn, htel, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep)

/-- **Smooth minorant transfer.** A bounded measurable `f` squeezed between the indicators of
`(-∞, γ - δ]` and `(-∞, γ]` turns a bound on `|E f(S) - E f(T)|` into a lower bound on the
lower tail of `S`. This is the form needed by a meta-converse. -/
theorem tail_transfer {S T : Ω → ℝ} (hS : Measurable S) (hT : Measurable T)
    {f : ℝ → ℝ} (hfm : Measurable f) {B γ δ e : ℝ} (hfb : ∀ x, |f x| ≤ B)
    (hf_le : ∀ x, f x ≤ (Iic γ).indicator (fun _ => (1 : ℝ)) x)
    (hf_ge : ∀ x, (Iic (γ - δ)).indicator (fun _ => (1 : ℝ)) x ≤ f x)
    (herr : |(∫ ω, f (S ω) ∂μ) - ∫ ω, f (T ω) ∂μ| ≤ e) :
    μ.real {ω | T ω ≤ γ - δ} - e ≤ μ.real {ω | S ω ≤ γ} := by
  have hfS : Integrable (fun ω => f (S ω)) μ :=
    Integrable.of_bound (hfm.comp hS).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfb _)
  have hfT : Integrable (fun ω => f (T ω)) μ :=
    Integrable.of_bound (hfm.comp hT).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfb _)
  have hmS : MeasurableSet {ω | S ω ≤ γ} := measurableSet_le hS measurable_const
  have hmT : MeasurableSet {ω | T ω ≤ γ - δ} := measurableSet_le hT measurable_const
  have h1 : ∫ ω, f (S ω) ∂μ ≤ μ.real {ω | S ω ≤ γ} := by
    rw [← integral_indicator_one hmS]
    refine integral_mono hfS ((integrable_const 1).indicator hmS) fun ω => ?_
    have := hf_le (S ω)
    by_cases h : S ω ≤ γ
    · simpa [Set.indicator, h] using this
    · simpa [Set.indicator, h] using this
  have h2 : μ.real {ω | T ω ≤ γ - δ} ≤ ∫ ω, f (T ω) ∂μ := by
    rw [← integral_indicator_one hmT]
    refine integral_mono ((integrable_const 1).indicator hmT) hfT fun ω => ?_
    have := hf_ge (T ω)
    by_cases h : T ω ≤ γ - δ
    · simpa [Set.indicator, h] using this
    · simpa [Set.indicator, h] using this
  have := (abs_le.1 herr).1
  linarith

end Swap

run_cmd do
  for decl in #[``taylor2_remainder_le, ``expand_expectation, ``lindeberg_swap,
      ``lindeberg_telescope, ``tail_transfer] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianErasureLindebergSwap
