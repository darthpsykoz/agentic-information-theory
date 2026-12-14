import InfoTheory.PaperProofs.GaussianErasureLindebergSwap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! The explicit smooth minorant used in the finite-blocklength converse. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clampUnit_mem (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampUnit_of_le {t : ℝ} (h : t ≤ 0) : clampUnit t = 0 := by
  unfold clampUnit
  exact max_eq_left ((min_le_right _ _).trans h)

private theorem clampUnit_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right h.2, max_eq_right h.1]

private theorem clampUnit_of_ge {t : ℝ} (h : 1 ≤ t) : clampUnit t = 1 := by
  simp [clampUnit, min_eq_left h]

private theorem clampUnit_hasDerivAt {q r : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (r t) t) (h₀ : r 0 = 0) (h₁ : r 1 = 0) (t : ℝ) :
    HasDerivAt (fun u => q (clampUnit u)) (r (clampUnit t)) t := by
  have hmid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun u => q (clampUnit u)) (r x) (Icc 0 1) x :=
    (hq x).hasDerivWithinAt.congr_of_mem (fun u hu => congrArg q (clampUnit_of_mem hu)) hx
  have hleft {x : ℝ} (hx : x ≤ 0) :
      HasDerivWithinAt (fun u => q (clampUnit u)) 0 (Iic 0) x :=
    (hasDerivAt_const x (q 0)).hasDerivWithinAt.congr_of_mem
      (fun u hu => congrArg q (clampUnit_of_le hu)) hx
  have hright {x : ℝ} (hx : 1 ≤ x) :
      HasDerivWithinAt (fun u => q (clampUnit u)) 0 (Ici 1) x :=
    (hasDerivAt_const x (q 1)).hasDerivWithinAt.congr_of_mem
      (fun u hu => congrArg q (clampUnit_of_ge hu)) hx
  by_cases ht₀ : t < 0
  · rw [clampUnit_of_le ht₀.le, h₀]
    exact (hleft ht₀.le).hasDerivAt (Iic_mem_nhds ht₀)
  by_cases he₀ : t = 0
  · subst t
    rw [clampUnit_of_le le_rfl, h₀]
    have hc : HasDerivWithinAt (fun u => q (clampUnit u)) 0 (Icc 0 1) 0 := by
      simpa only [h₀] using hmid (x := 0) (by norm_num)
    have hunion : Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 := by
      ext u
      simp only [mem_union, mem_Iic, mem_Icc]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        exact (le_total u 0).imp_right fun h' => ⟨h', h⟩
    exact ((hleft (x := 0) le_rfl).union hc).hasDerivAt (hunion ▸ Iic_mem_nhds (by norm_num))
  by_cases ht₁ : t < 1
  · have ht₀' : 0 < t := lt_of_le_of_ne (le_of_not_gt ht₀) (fun h => he₀ h.symm)
    rw [clampUnit_of_mem ⟨ht₀'.le, ht₁.le⟩]
    exact (hmid ⟨ht₀'.le, ht₁.le⟩).hasDerivAt (Icc_mem_nhds ht₀' ht₁)
  by_cases he₁ : t = 1
  · subst t
    rw [clampUnit_of_ge le_rfl, h₁]
    have hc : HasDerivWithinAt (fun u => q (clampUnit u)) 0 (Icc 0 1) 1 := by
      simpa only [h₁] using hmid (x := 1) (by norm_num)
    have hunion : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext u
      simp only [mem_union, mem_Ici, mem_Icc]
      constructor
      · rintro (h | h)
        · exact h.1
        · linarith
      · intro h
        exact (le_total u 1).imp_left fun h' => ⟨h, h'⟩
    exact (hc.union (hright (x := 1) le_rfl)).hasDerivAt (hunion ▸ Ici_mem_nhds (by norm_num))
  · have ht₁' : 1 < t := lt_of_le_of_ne (le_of_not_gt ht₁) (fun h => he₁ h.symm)
    rw [clampUnit_of_ge ht₁'.le, h₁]
    exact (hright ht₁'.le).hasDerivAt (Ici_mem_nhds ht₁')

private def quinticPolynomial (t : ℝ) : ℝ := 10*t^3 - 15*t^4 + 6*t^5
private def quinticP1 (t : ℝ) : ℝ := 30*t^2*(1-t)^2
private def quinticP2 (t : ℝ) : ℝ := 60*t*(1-t)*(1-2*t)
private def quinticP3 (t : ℝ) : ℝ := 60*(1-6*t*(1-t))

private theorem quinticPolynomial_hasDerivAt (t : ℝ) :
    HasDerivAt quinticPolynomial (quinticP1 t) t := by
  unfold quinticPolynomial quinticP1
  convert (((hasDerivAt_id t).pow 3).const_mul 10 |>.sub
    (((hasDerivAt_id t).pow 4).const_mul 15)).add (((hasDerivAt_id t).pow 5).const_mul 6)
    using 1 <;> (try funext u) <;> dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

private theorem quinticP1_hasDerivAt (t : ℝ) : HasDerivAt quinticP1 (quinticP2 t) t := by
  unfold quinticP1 quinticP2
  convert (((hasDerivAt_id t).pow 2).const_mul 30).mul
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2) using 1 <;> (try funext u) <;> dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

private theorem quinticP2_hasDerivAt (t : ℝ) : HasDerivAt quinticP2 (quinticP3 t) t := by
  unfold quinticP2 quinticP3
  convert ((hasDerivAt_id t).const_mul 60 |>.mul
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).mul
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2))
    using 1 <;> (try funext u) <;> dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

/-- The proposition's quintic on the open unit interval, constant outside it. -/
def quinticProfile (t : ℝ) : ℝ := quinticPolynomial (clampUnit t)

def quinticProfileFirst (t : ℝ) : ℝ := quinticP1 (clampUnit t)

def quinticProfileSecond (t : ℝ) : ℝ := quinticP2 (clampUnit t)

theorem quinticProfile_eq_piecewise (t : ℝ) :
    quinticProfile t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10*t^3 - 15*t^4 + 6*t^5 := by
  by_cases hlo : t ≤ 0
  · simp [quinticProfile, clampUnit_of_le hlo, quinticPolynomial, hlo]
  by_cases hhi : 1 ≤ t
  · norm_num [quinticProfile, clampUnit_of_ge hhi, quinticPolynomial, hlo, hhi]
  · simp [quinticProfile, clampUnit_of_mem ⟨le_of_not_ge hlo, le_of_not_ge hhi⟩,
      quinticPolynomial, hlo, hhi]

theorem quinticProfile_hasDerivAt (t : ℝ) : HasDerivAt quinticProfile (quinticProfileFirst t) t :=
  clampUnit_hasDerivAt quinticPolynomial_hasDerivAt (by norm_num [quinticP1])
    (by norm_num [quinticP1]) t

theorem quinticProfileFirst_hasDerivAt (t : ℝ) :
    HasDerivAt quinticProfileFirst (quinticProfileSecond t) t :=
  clampUnit_hasDerivAt quinticP1_hasDerivAt (by norm_num [quinticP2])
    (by norm_num [quinticP2]) t

private theorem quinticProfile_unit (t : ℝ) : quinticProfile t ∈ Icc (0 : ℝ) 1 := by
  have hmon : MonotoneOn quinticPolynomial (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (quinticPolynomial_hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => (quinticPolynomial_hasDerivAt x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(quinticPolynomial_hasDerivAt x).deriv]; unfold quinticP1; positivity)
  have hm := clampUnit_mem t
  exact ⟨by simpa [quinticProfile, quinticPolynomial] using hmon (by norm_num) hm hm.1,
    by
      have h := hmon hm (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hm.2
      norm_num [quinticProfile, quinticPolynomial] at h ⊢
      exact h⟩

private theorem quinticProfileFirst_bound (t : ℝ) : |quinticProfileFirst t| ≤ 15/8 := by
  let x := clampUnit t
  have hx := clampUnit_mem t
  have hp : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hu : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  have hs : (x*(1-x))^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hp hu _
  have heq : quinticProfileFirst t = 30 * (x*(1-x))^2 := by
    change quinticP1 x = _
    unfold quinticP1
    ring
  rw [heq, abs_of_nonneg (by positivity)]
  linarith

private theorem quinticProfileSecond_bound (t : ℝ) :
    |quinticProfileSecond t| ≤ 10/Real.sqrt 3 := by
  let x := clampUnit t
  let u := |1-2*x|
  have hu : 0 ≤ u := abs_nonneg _
  have hx := clampUnit_mem t
  have hs₀ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs₂ : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have habs : |quinticProfileSecond t| = 15*u*(1-u^2) := by
    change |quinticP2 x| = _
    unfold quinticP2
    rw [abs_mul, abs_of_nonneg (by have hx₀ := hx.1; have hx₁ := hx.2; positivity :
      0 ≤ 60*x*(1-x))]
    have hu₂ : u^2 = (1-2*x)^2 := sq_abs _
    change 60*x*(1-x)*u = _
    rw [hu₂]
    ring
  have hfactor : (Real.sqrt 3*u-1)^2 * (Real.sqrt 3*u+2) =
      2-3*Real.sqrt 3*u*(1-u^2) := by
    linear_combination (Real.sqrt 3*u^3) * hs₂
  have hnonneg : 0 ≤ (Real.sqrt 3*u - 1)^2 * (Real.sqrt 3*u+2) := by positivity
  rw [habs, le_div_iff₀ hs₀]
  rw [hfactor] at hnonneg
  nlinarith only [hnonneg]

private theorem quinticProfileSecond_lipschitz (a b : ℝ) :
    |quinticProfileSecond a - quinticProfileSecond b| ≤ 60*|a-b| := by
  have hq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖quinticP3 x‖ ≤ 60 := by
    rw [Real.norm_eq_abs, abs_le, quinticP3]
    have hl := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hu : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    constructor <;> nlinarith
  have hq' := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (quinticP2_hasDerivAt x).hasDerivWithinAt) hq
    (clampUnit_mem b) (clampUnit_mem a)
  have hc : LipschitzWith 1 clampUnit :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_min 1).const_max 0
  have hc' : |clampUnit a - clampUnit b| ≤ |a-b| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hc.dist_le_mul a b
  simp only [Real.norm_eq_abs] at hq'
  exact hq'.trans (mul_le_mul_of_nonneg_left hc' (by norm_num))

/-- Explicit quintic approximation to a lower-tail indicator. -/
noncomputable def quinticMinorant (γ δ x : ℝ) : ℝ := quinticProfile ((γ-x)/δ)

private noncomputable def quinticMinorantFirst (γ δ x : ℝ) : ℝ :=
  (-δ⁻¹) * quinticProfileFirst ((γ-x)/δ)

private noncomputable def quinticMinorantSecond (γ δ x : ℝ) : ℝ :=
  (δ⁻¹)^2 * quinticProfileSecond ((γ-x)/δ)

/-- All derivative, bound, and indicator hypotheses hold with the paper's
constants for the explicit quintic minorant. -/
theorem quinticMinorant_bounds (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x, HasDerivAt (quinticMinorant γ δ) (quinticMinorantFirst γ δ x) x) ∧
    (∀ x, HasDerivAt (quinticMinorantFirst γ δ) (quinticMinorantSecond γ δ x) x) ∧
    (∀ x, |quinticMinorant γ δ x| ≤ 1) ∧
    (∀ x, |quinticMinorantFirst γ δ x| ≤ 15/(8*δ)) ∧
    (∀ x, |quinticMinorantSecond γ δ x| ≤ 10/(Real.sqrt 3*δ^2)) ∧
    (∀ a b, |quinticMinorantSecond γ δ a-quinticMinorantSecond γ δ b| ≤
      (60/δ^3)*|a-b|) ∧
    (∀ x, (Iic (γ-δ)).indicator (fun _ => (1 : ℝ)) x ≤ quinticMinorant γ δ x) ∧
    (∀ x, quinticMinorant γ δ x ≤ (Iic γ).indicator (fun _ => (1 : ℝ)) x) := by
  have hv (x : ℝ) : HasDerivAt (fun y : ℝ => (γ-y)/δ) (-δ⁻¹) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_const x γ).sub (hasDerivAt_id x)).mul_const δ⁻¹
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change HasDerivAt (fun y => quinticProfile ((γ-y)/δ)) _ x
    simpa only [quinticMinorantFirst, Function.comp_def, mul_comm (quinticProfileFirst _)] using
      (quinticProfile_hasDerivAt _).comp x (hv x)
  · intro x
    convert ((quinticProfileFirst_hasDerivAt _).comp x (hv x)).const_mul (-δ⁻¹) using 1
    · rfl
    · unfold quinticMinorantSecond
      ring
  · intro x
    have h := quinticProfile_unit ((γ-x)/δ)
    simpa [quinticMinorant, abs_of_nonneg h.1] using h.2
  · intro x
    unfold quinticMinorantFirst
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ)]
    calc
      _ ≤ δ⁻¹ * (15/8) :=
        mul_le_mul_of_nonneg_left (quinticProfileFirst_bound _) (inv_nonneg.mpr hδ.le)
      _ = _ := by field_simp
  · intro x
    unfold quinticMinorantSecond
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ δ⁻¹^2 * (10/Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left (quinticProfileSecond_bound _) (sq_nonneg _)
      _ = _ := by field_simp
  · intro a b
    unfold quinticMinorantSecond
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ δ⁻¹^2 * (60*|(γ-a)/δ-(γ-b)/δ|) :=
        mul_le_mul_of_nonneg_left (quinticProfileSecond_lipschitz _ _) (sq_nonneg _)
      _ = _ := by
        rw [← sub_div, show γ-a-(γ-b) = -(a-b) by ring, abs_div, abs_neg, abs_of_pos hδ]
        field_simp
  · intro x
    by_cases hx : x ≤ γ-δ
    · have h : 1 ≤ (γ-x)/δ := (le_div_iff₀ hδ).2 (by linarith)
      simp [indicator_of_mem (s := Iic (γ-δ)) hx, quinticMinorant, quinticProfile_eq_piecewise, h,
        not_le.mpr (zero_lt_one.trans_le h)]
    · simpa [indicator_of_notMem (s := Iic (γ-δ)) hx, quinticMinorant] using
        (quinticProfile_unit ((γ-x)/δ)).1
  · intro x
    by_cases hx : x ≤ γ
    · simpa [indicator_of_mem (s := Iic γ) hx, quinticMinorant] using (quinticProfile_unit ((γ-x)/δ)).2
    · have h : (γ-x)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [indicator_of_notMem (s := Iic γ) hx, quinticMinorant, quinticProfile_eq_piecewise, h]

/-- The explicit quintic gives the stated finite-array lower-tail inequality
with coefficient (60/δ^3). -/
theorem quinticTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X G : Fin n → Ω → ℝ)
    (hInd : iIndepFun (Sum.elim X G) μ)
    (hXm : ∀ i, Measurable (X i)) (hGm : ∀ i, Measurable (G i))
    (hX : ∀ i, MemLp (X i) 3 μ) (hG : ∀ i, MemLp (G i) 3 μ)
    (hm1 : ∀ i, ∫ ω, X i ω ∂μ = ∫ ω, G i ω ∂μ)
    (hm2 : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = ∫ ω, G i ω ^ 2 ∂μ)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (∑ i, G i ω) ≤ γ - δ} -
        (60/δ^3) * ∑ i, ((∫ ω, |X i ω|^3 ∂μ) + ∫ ω, |G i ω|^3 ∂μ) ≤
      μ.real {ω | (∑ i, X i ω) ≤ γ} := by
  classical
  let f := quinticMinorant γ δ
  obtain ⟨hf, hf', hb, hb', hb'', hLip, hlow, hhigh⟩ := quinticMinorant_bounds γ hδ
  have hmeas : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hf x).continuousAt)).measurable
  let Y : Fin n ⊕ Fin n → Ω → ℝ := Sum.elim X G
  have hYm (i : Fin n ⊕ Fin n) : Measurable (Y i) := by
    rcases i with i | i
    · exact hXm i
    · exact hGm i
  let T (k : Fin n) :=
    (Finset.univ.filter fun i : Fin n => (k : ℕ) < i).disjSum
      (Finset.univ.filter fun i : Fin n => (i : ℕ) < k)
  let S (k : Fin n) : Ω → ℝ := ∑ j ∈ T k, Y j
  have hSm (k : Fin n) : Measurable (S k) := by
    have h : S k = fun ω => ∑ j ∈ T k, Y j ω := by
      funext ω
      simp only [S, Finset.sum_apply]
    rw [h]
    exact Finset.measurable_sum _ fun j _ => hYm j
  have hSX (k : Fin n) : IndepFun (S k) (X k) μ :=
    hInd.indepFun_finsetSum_of_notMem hYm (s := T k) (i := Sum.inl k) (by simp [T])
  have hSG (k : Fin n) : IndepFun (S k) (G k) μ :=
    hInd.indepFun_finsetSum_of_notMem hYm (s := T k) (i := Sum.inr k) (by simp [T])
  let H (d : ℕ) (ω : Ω) := ∑ i : Fin n, if (i : ℕ) < d then G i ω else X i ω
  let E (d : ℕ) := ∫ ω, f (H d ω) ∂μ
  have hH (k : Fin n) (d : ℕ) (hd : d = k.val ∨ d = k.val+1) (ω : Ω) :
      H d ω = S k ω + (if k.val < d then G k ω else X k ω) := by
    have hS (k : Fin n) : S k ω = ∑ i : Fin n,
        ((if k.val < i.val then X i ω else 0) + (if i.val < k.val then G i ω else 0)) := by
      simp only [S, T, Y, Finset.sum_apply, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_filter, Finset.sum_add_distrib, Pi.add_apply]
      simp only [Finset.sum_apply, ite_apply, Pi.zero_apply]
    have hsingle : (∑ i : Fin n, if i = k then
        (if k.val < d then G k ω else X k ω) else 0) =
        (if k.val < d then G k ω else X k ω) := by simp
    rw [hS, ← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hik : i = k
    · subst i
      simp
    · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
      by_cases hi : i.val < k.val
      · have hid : i.val < d := by omega
        simp [hi, hid, hik, show ¬k.val < i.val by omega]
      · have hid : ¬i.val < d := by omega
        simp [hi, hid, hik, show k.val < i.val by omega]
  have step (k : Fin n) :
      |E k.val - E (k.val+1)| ≤
        (60/δ^3) * ((∫ ω, |X k ω|^3 ∂μ) + ∫ ω, |G k ω|^3 ∂μ) := by
    have e1 : E k.val = ∫ ω, f (S k ω + X k ω) ∂μ := by
      simp [E, hH k k.val (Or.inl rfl)]
    have e2 : E (k.val+1) = ∫ ω, f (S k ω + G k ω) ∂μ := by
      simp [E, hH k (k.val+1) (Or.inr rfl)]
    rw [e1, e2]
    have hpow (Z : Ω → ℝ) (hZ : MemLp Z 3 μ) : Integrable (fun ω => |Z ω|^3) μ := by
      simpa only [Real.norm_eq_abs] using hZ.integrable_norm_pow (p := 3) (by decide)
    exact GaussianErasureLindebergSwap.lindeberg_swap hf hf' hLip hb hb' hb''
      (hSm k) (hXm k) (hGm k) (hSX k) (hSG k)
      ((hX k).integrable (by norm_num)) ((hX k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
      (hpow _ (hX k)) ((hG k).integrable (by norm_num))
      ((hG k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
      (hpow _ (hG k)) (hm1 k) (hm2 k)
  have htel : E 0 - E n = ∑ k : Fin n, (E k.val - E (k.val+1)) := by
    calc
      E 0 - E n = ∑ k ∈ Finset.range n, (E k - E (k+1)) := (Finset.sum_range_sub' E n).symm
      _ = _ := (Fin.sum_univ_eq_sum_range (fun k => E k - E (k+1)) n).symm
  have herr : |(∫ ω, f (∑ i, X i ω) ∂μ) - ∫ ω, f (∑ i, G i ω) ∂μ| ≤
      (60/δ^3) * ∑ i, ((∫ ω, |X i ω|^3 ∂μ) + ∫ ω, |G i ω|^3 ∂μ) := by
    have e0 : E 0 = ∫ ω, f (∑ i, X i ω) ∂μ := by simp [E, H]
    have en : E n = ∫ ω, f (∑ i, G i ω) ∂μ := by simp [E, H]
    rw [← e0, ← en, htel, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => step k))
  exact GaussianErasureLindebergSwap.tail_transfer
    (Finset.measurable_sum _ fun i _ => hXm i)
    (Finset.measurable_sum _ fun i _ => hGm i) hmeas hb hhigh hlow herr

open Lean in
run_cmd do
  for result in #[``quinticProfile, ``quinticProfile_eq_piecewise, ``quinticProfile_hasDerivAt,
      ``quinticProfileFirst_hasDerivAt, ``quinticMinorant, ``quinticMinorant_bounds, ``quinticTail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
